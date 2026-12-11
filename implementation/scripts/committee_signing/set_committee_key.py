#!/usr/bin/env python3
"""P2-R78: propose SetCommitteeKey (governance class 3) to the operator's own node. PRIVATE.

A re-anchor of the tower committee key (OPERATOR-REANCHOR.md step 3). dytallix-cli has no class-3
change, so this script builds the action and lets dytallix-cli (towers/public-hooks build, not
the installed 0.1.0 `dytallix`) do everything else: the body around it, keystore signing and
submission.

    prepare  checks the key against the node's refusals, captures the views at one height, has
             `dytallix governance prepare deposit` write a body for the next proposal ID and puts
             the proposal in place of its one action (every other field is the CLI's), then
             `governance inspect`s it.  Writes DIR/{proposal,body,context,...}.json.
    sign     `governance sign` over DIR/body.json (keystore passphrase on the terminal, or
             DYTALLIX_KEYSTORE_PASSPHRASE_FILE), after checking the body still carries the
             prepared proposal.  Writes DIR/signed.json.
    submit   rechecks the tower and the proposal ID on the node; a dry run unless --yes, then
             `governance submit`.
    status   the proposal and /tower/keys; whether the key is current.

Wire facts (dytallix towers/public-hooks 6886eb8): action data is CommitteeChange::action_data
(u32 LE variant 0, u64 LE key length, key, u64 LE effective_epoch); the digest is sha3-256 over
"DYTALLIX/GOVERNANCE-ACTION-V1\\0" || class u16 BE || data length u32 BE || data. The node
checks the key length when the proposal is admitted, but the epoch and key-reuse rules only when
it executes, after deposit and voting; prepare and submit check them early, against the floor
now. The floor rises while the committee keeps certifying. "Ever had a span" is not queryable:
only a key that a rotation introduced (/tower/rotation/<id>) is caught here.

    python3 -B set_committee_key.py prepare --node http://127.0.0.1:26657 --cli PATH \\
        --chain-id CHAIN --proposer ACCOUNT_ID_HEX --public-key-hex-file svc/public_key.hex \\
        --effective-epoch E --gas-limit G --maximum-fee-udrt F --out DIR
    python3 -B set_committee_key.py sign --cli PATH --dir DIR --wallet NAME
    python3 -B set_committee_key.py submit --node URL --cli PATH --dir DIR [--yes]
    python3 -B set_committee_key.py status --node URL --proposal-id N [--public-key-hex-file F]
"""
import argparse
import base64
import copy
import hashlib
import ipaddress
import json
import pathlib
import struct
import subprocess
import sys
import urllib.parse
import urllib.request

PUBLIC_KEY_BYTES = 1952
CLASS_COMMITTEE = 3
GOVERNANCE_ACTION_PREFIX = b"DYTALLIX/GOVERNANCE-ACTION-V1\0"
U64_MAX = 2**64 - 1
RPC_LIMIT = 8 << 20


class Refused(Exception):
    pass


# --- encoding (governance_action.rs:149-165, ordinary_v3.rs:64-74) ---

def action_data(public_key, effective_epoch):
    return struct.pack("<IQ", 0, len(public_key)) + bytes(public_key) + struct.pack("<Q", effective_epoch)


def action_digest(action_class, data):
    return hashlib.sha3_256(GOVERNANCE_ACTION_PREFIX + struct.pack(">HI", action_class, len(data)) + data).digest()


def proposal_action(proposal_id, public_key, effective_epoch):
    """ordinary_v3::Action::GovernanceProposal as serde_json writes it."""
    data = action_data(public_key, effective_epoch)
    return {"type": "GovernanceProposal", "proposal_id": str(proposal_id), "action_class": CLASS_COMMITTEE,
            "action_data": list(data), "action_digest": list(action_digest(CLASS_COMMITTEE, data))}


def with_action(template, action):
    """The CLI's deposit body for the same proposal ID, with the proposal as its one action."""
    actions = template.get("actions")
    if not (isinstance(actions, list) and len(actions) == 1 and actions[0].get("type") == "GovernanceDeposit"
            and actions[0].get("proposal_id") == action["proposal_id"]):
        raise Refused(f"template body is not one deposit on proposal {action['proposal_id']}: {actions}")
    body = copy.deepcopy(template)
    body["actions"] = [action]
    return body


def context_from_views(profile, account):
    """SigningContext from the account and profile views (dytallix-sdk ordinary_v2.rs:229-242)."""
    if profile["context"] != account["context"]:
        raise Refused("profile and account views report different committed state")
    domain = account["domain"]
    return {"domain": {"network": domain["network"], "chain_id": domain["chain_id"],
                       "genesis_digest": list(bytes.fromhex(domain["genesis_digest"])),
                       "account_id": list(bytes.fromhex(domain["account_id"]))},
            "current_key": account["current_key"],
            "authorization_generation": account["authorization_generation"],
            "spending_nonce": account["spending_nonce"],
            "committed": profile["context"],
            "profile_digest": list(bytes.fromhex(account["profile_digest"])),
            "protected": account["protected"]}


# --- the node's refusals (governance_actions.rs:181-187, 212-246) ---

def tower_floor(status, keys):
    last = status["last_certified_epoch"]
    if last is None:
        nxt = 0
    elif last >= U64_MAX:
        return None
    else:
        nxt = last + 1
    return max(nxt, keys["current_effective_epoch"])


def precheck(public_key, effective_epoch, status, keys, rotation=None, max_action_bytes=None):
    """Raise Refused with the node's rule name; return the floor."""
    if len(public_key) != PUBLIC_KEY_BYTES:
        raise Refused(f"GOVERNANCE_TOWER_KEY: the key is {len(public_key)} bytes, not {PUBLIC_KEY_BYTES}")
    if not (isinstance(effective_epoch, int) and 0 <= effective_epoch <= U64_MAX):
        raise Refused(f"effective_epoch {effective_epoch} is not a u64")
    size = len(action_data(public_key, effective_epoch))
    if max_action_bytes is not None and size > max_action_bytes:
        raise Refused(f"the action is {size} bytes, above the profile's max_governance_action_bytes "
                      f"{max_action_bytes}")
    floor = tower_floor(status, keys)
    if floor is None or effective_epoch < floor:
        raise Refused(f"GOVERNANCE_TOWER_EPOCH: effective_epoch {effective_epoch} is below the floor {floor} "
                      f"(last certified {status['last_certified_epoch']}, current key from "
                      f"{keys['current_effective_epoch']})")
    key_id = hashlib.sha3_256(public_key).hexdigest()
    pending = keys.get("pending") or {}
    if key_id in (keys["current_key_id_hex"].lower(), str(pending.get("key_id_hex", "")).lower()):
        raise Refused(f"GOVERNANCE_TOWER_KEY_REUSED: {key_id} is the current or pending key")
    if rotation is not None:
        raise Refused(f"GOVERNANCE_TOWER_KEY_REUSED: a rotation introduced {key_id}, so it has had a span")
    return floor


# --- node ---

def loopback(url):
    """dytallix-cli takes only http://<literal loopback IP>:PORT (ordinary.rs:390-396)."""
    parts = urllib.parse.urlsplit(url)
    try:
        ok = parts.scheme == "http" and parts.port and ipaddress.ip_address(parts.hostname).is_loopback
    except (ValueError, TypeError):
        ok = False
    if not ok:
        raise Refused(f"--node must be http://<loopback IP>:PORT (the operator's own node), not {url}")
    return url.rstrip("/")


class Node:
    def __init__(self, url):
        self.url = loopback(url)

    def query(self, path):
        """abci_query value as JSON (None for an absent record)."""
        url = f"{self.url}/abci_query?" + urllib.parse.urlencode({"path": json.dumps(path)})
        with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(url, timeout=30) as resp:
            body = json.loads(resp.read(RPC_LIMIT))
        if body.get("error"):
            raise Refused(f"{path}: {body['error']}")
        response = body["result"]["response"]
        if int(response.get("code") or 0) != 0:
            raise Refused(f"{path}: {response.get('log')}")
        return json.loads(base64.b64decode(response["value"], validate=True))


def capture_views(node, account_id, attempts=5):
    """Profile, account and governance views at one height (validate_views needs one context)."""
    for _ in range(attempts):
        views = {"profile": node.query("/ordinary/profile"),
                 "account": node.query(f"/ordinary/account/{account_id}"),
                 "governance-profile": node.query("/ordinary/profile_v3")}
        if views["account"] is None:
            raise Refused(f"account {account_id} is absent from committed state")
        if len({json.dumps(v["context"], sort_keys=True) for v in views.values()}) == 1:
            return views
    raise Refused(f"the chain moved on during each of {attempts} captures; try again")


def tower_view(node, public_key):
    key_id = hashlib.sha3_256(public_key).hexdigest()
    return node.query("/tower/status"), node.query("/tower/keys"), node.query(f"/tower/rotation/{key_id}")


# --- commands ---

def run_cli(argv, prompts=False):
    """stdin (and, when the command may prompt, stderr) stay the terminal: a keystore asks for its
    passphrase there."""
    p = subprocess.run(argv, stdout=subprocess.PIPE, stderr=None if prompts else subprocess.PIPE, text=True)
    if p.returncode != 0:
        tail = ((p.stderr or "") + p.stdout).strip()[-600:]
        raise Refused(f"{' '.join(argv[1:3])} failed ({p.returncode}): {tail}")
    return p.stdout


def run_submit(argv, run=run_cli, attempts=3):
    """Again only when the views moved between dytallix-cli's refresh queries (before CheckTx)."""
    for attempt in range(attempts):
        try:
            return run(argv)
        except Refused as e:
            if "chain advanced" not in str(e) or attempt == attempts - 1:
                raise


def inputs(d):
    return ["--profile", str(d / "profile.json"), "--account", str(d / "account.json"),
            "--context", str(d / "context.json"), "--governance-profile", str(d / "governance-profile.json")]


def read_key(path):
    text = pathlib.Path(path).read_text().strip()
    try:
        return bytes.fromhex(text)
    except ValueError as e:
        raise Refused(f"{path} is not hex: {e}") from e


def expected_action(d):
    p = json.loads((d / "proposal.json").read_text())
    return proposal_action(p["proposal_id"], bytes.fromhex(p["public_key_hex"]), p["effective_epoch"]), p


def prepare(a, node, run=run_cli):
    key = read_key(a.public_key_hex_file)
    account_id = a.proposer.lower()
    if len(account_id) != 64 or any(c not in "0123456789abcdef" for c in account_id):
        raise Refused("--proposer is the proposer's 32-byte account ID in hex")
    views = capture_views(node, account_id)
    if views["profile"]["context"]["chain_id"] != a.chain_id:
        raise Refused(f"the node serves chain {views['profile']['context']['chain_id']}, not {a.chain_id}")
    governance = views["governance-profile"]
    if not governance.get("enabled") or not governance.get("fee_profile"):
        raise Refused("governance is not enabled on this chain")
    status, keys, rotation = tower_view(node, key)
    floor = precheck(key, a.effective_epoch, status, keys, rotation,
                     governance["fee_profile"]["max_governance_action_bytes"])
    proposal_id = int(governance["next_proposal_id"])
    d = pathlib.Path(a.out)
    d.mkdir(parents=True, exist_ok=True)
    for name, view in views.items():
        (d / f"{name}.json").write_text(json.dumps(view))
    (d / "context.json").write_text(json.dumps(context_from_views(views["profile"], views["account"])))
    height = int(views["profile"]["context"]["height"])
    run([a.cli, "governance", "prepare", "deposit", *inputs(d), "--proposal-id", str(proposal_id),
         "--amount-udgt", "1", "--memo", a.memo, "--expiry-height", str(height + 1 + a.expiry_blocks),
         "--gas-limit", str(a.gas_limit), "--maximum-fee-udrt", str(a.maximum_fee_udrt),
         "--output", str(d / "template.json")])
    action = proposal_action(proposal_id, key, a.effective_epoch)
    (d / "body.json").write_text(json.dumps(with_action(json.loads((d / "template.json").read_text()), action)))
    data = action_data(key, a.effective_epoch)
    summary = {"chain_id": a.chain_id, "proposer": account_id, "proposal_id": proposal_id,
               "public_key_hex": key.hex(), "key_id_hex": hashlib.sha3_256(key).hexdigest(),
               "effective_epoch": a.effective_epoch, "floor_now": floor, "frozen": status["frozen"],
               "action_data_sha3_hex": hashlib.sha3_256(data).hexdigest(),
               "action_digest_hex": action_digest(CLASS_COMMITTEE, data).hex()}
    (d / "proposal.json").write_text(json.dumps(summary, indent=1))
    run([a.cli, "governance", "inspect", *inputs(d), "--body", str(d / "body.json")])
    if not status["frozen"]:
        summary["warning"] = ("the tower is not frozen: the floor rises with every certified epoch during "
                              "deposit and voting, and execution refuses an effective epoch below it")
    return summary


def sign(d, cli, wallet, key_file, run=run_cli):
    action, _ = expected_action(d)
    if json.loads((d / "body.json").read_text())["actions"] != [action]:
        raise Refused("body.json no longer carries the prepared proposal")
    who = ["--wallet", wallet] if wallet else ["--key-file", str(key_file)]
    run([cli, "governance", "sign", *inputs(d), "--body", str(d / "body.json"), *who,
         "--output", str(d / "signed.json")], prompts=True)
    return {"status": "signed", "signed": str(d / "signed.json")}


def submit(d, cli, node, yes, run=run_cli):
    action, p = expected_action(d)
    if json.loads((d / "signed.json").read_text())["body"]["actions"] != [action]:
        raise Refused("signed.json does not carry the prepared proposal")
    key = bytes.fromhex(p["public_key_hex"])
    status, keys, rotation = tower_view(node, key)
    floor = precheck(key, p["effective_epoch"], status, keys, rotation)
    next_id = int(node.query("/ordinary/profile_v3")["next_proposal_id"])
    if next_id != p["proposal_id"]:
        raise Refused(f"proposal ID {p['proposal_id']} is taken (next is {next_id}); prepare and sign again")
    report = {"proposal_id": p["proposal_id"], "key_id_hex": hashlib.sha3_256(key).hexdigest(),
              "effective_epoch": p["effective_epoch"], "floor_now": floor, "node": node.url}
    if not yes:
        return dict(report, status="dry_run", note="checks pass; --yes submits (an admitted rule failure is charged)")
    out = run_submit([cli, "governance", "submit", *inputs(d), "--endpoint", node.url, "--signed", str(d / "signed.json")], run)
    return dict(report, status="submitted", cli=out)


def status_report(node, proposal_id, key=None):
    keys = node.query("/tower/keys")
    report = {"proposal": node.query(f"/governance/proposal/{proposal_id}"), "tower_keys": keys}
    if key is not None:
        report["key_is_current"] = hashlib.sha3_256(key).hexdigest() == keys["current_key_id_hex"].lower()
    return report


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prepare")
    for flag in ("--node", "--cli", "--chain-id", "--proposer", "--public-key-hex-file", "--out"):
        p.add_argument(flag, required=True)
    for flag in ("--effective-epoch", "--gas-limit", "--maximum-fee-udrt"):
        p.add_argument(flag, type=int, required=True)
    p.add_argument("--expiry-blocks", type=int, default=100)
    p.add_argument("--memo", default="")
    s = sub.add_parser("sign")
    s.add_argument("--cli", required=True)
    s.add_argument("--dir", required=True)
    who = s.add_mutually_exclusive_group(required=True)
    who.add_argument("--wallet")
    who.add_argument("--key-file")
    u = sub.add_parser("submit")
    for flag in ("--node", "--cli", "--dir"):
        u.add_argument(flag, required=True)
    u.add_argument("--yes", action="store_true", help="submit; without it, check and print only")
    t = sub.add_parser("status")
    t.add_argument("--node", required=True)
    t.add_argument("--proposal-id", type=int, required=True)
    t.add_argument("--public-key-hex-file")
    a = ap.parse_args(argv)
    try:
        if a.cmd == "prepare":
            out = prepare(a, Node(a.node))
        elif a.cmd == "sign":
            out = sign(pathlib.Path(a.dir), a.cli, a.wallet, a.key_file)
        elif a.cmd == "submit":
            out = submit(pathlib.Path(a.dir), a.cli, Node(a.node), a.yes)
        else:
            key = read_key(a.public_key_hex_file) if a.public_key_hex_file else None
            out = status_report(Node(a.node), a.proposal_id, key)
    except Refused as e:
        print(json.dumps({"refused": str(e)}))
        return 1
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
