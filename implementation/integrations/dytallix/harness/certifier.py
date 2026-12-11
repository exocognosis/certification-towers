#!/usr/bin/env python3
"""Plan 2 Task 9 step 4 (P2-R72): the committee as run_tower_e2e.py's --certifier-cmd.

DEVELOPMENT ONLY. It runs inside the tower end-to-end container (the private
dyt-tower-certifier image: MP-SPDZ in /opt/latagg/mp-spdz, latagg-checkpoint built under
/opt/latagg/lattice-aggregation/target), with this repository mounted read-only at /latagg.
Environment from run_tower_e2e.py: TOWER_RPC, TOWER_CHAIN_ID, TOWER_EPOCH_LENGTH,
TOWER_SEED_HEX, TOWER_WORK. With --devnet devnet.json (devnet.py, step 5) the chain id, epoch
length, seed and node adapters come from that file, and each member reads its own validator's
node (matched by validator address).

1. waits for boundary h (the first multiple of E at or above --seats-epoch * E) to be final,
   and reads the validator set at h from the node;
2. sets up one member per validator (members_dev, dytallix finality, S = --seats), each
   finding its seats by its validator address;
3. runs the dealerless keygen through the setup relay (members.MemberCommittee);
4. bootstrap handover: the chain starts with the test committee key (from the public test
   seed TOWER_SEED_HEX). This script derives it, checks it is the chain's current key, and has
   it sign committee-rotation/v1 to the members' key with effective_epoch = h / E; it submits
   the rotation and waits until the chain shows it pending;
5. starts one tower-certifier daemon per member and waits on them (run_tower_e2e.py stops
   the whole process group).
"""
import argparse
import base64
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import time
import urllib.parse
import urllib.request

LATAGG = pathlib.Path(os.environ.get("LATAGG_SRC", "/latagg"))
SCRIPTS = LATAGG / "scripts" / "committee_signing"
sys.path.insert(0, str(SCRIPTS))
os.environ.setdefault("CARGO_TARGET_DIR", "/opt/latagg/lattice-aggregation/target")

import members as MS  # noqa: E402
import mldsa65_ref as R  # noqa: E402
import run_committee_signing as RCS  # noqa: E402

MPSPDZ = os.environ.get("LATAGG_MPSPDZ", "/opt/latagg/mp-spdz")


def log(message):
    print(f"[harness {time.strftime('%H:%M:%S')}] {message}", flush=True)


def rpc(method, **params):
    url = os.environ["TOWER_RPC"].rstrip("/") + "/" + method
    if params:
        url += "?" + urllib.parse.urlencode(params)
    with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(url, timeout=30) as resp:
        body = json.loads(resp.read())
    if body.get("error"):
        raise RuntimeError(f"{method}: {body['error']}")
    return body["result"]


def query(path):
    response = rpc("abci_query", path=json.dumps(path))["response"]
    if int(response.get("code") or 0) != 0:
        raise RuntimeError(f"{path}: {response.get('log')}")
    return json.loads(base64.b64decode(response["value"]))


def height():
    return int(rpc("status")["sync_info"]["latest_block_height"])


def wait_height(target, timeout_s):
    deadline = time.time() + timeout_s
    while height() < target:
        if time.time() > deadline:
            raise SystemExit(f"the chain did not reach height {target} in {timeout_s} s")
        time.sleep(2)


def validators_at(h):
    out, page = [], 1
    while True:
        result = rpc("validators", height=h, page=page, per_page=100)
        out += result["validators"]
        if len(out) >= int(result["total"]):
            return out
        page += 1


def cli(*args):
    p = subprocess.run([str(RCS.CHECKPOINT_CLI), *map(str, args)], capture_output=True, text=True)
    reply = json.loads(p.stdout.strip().splitlines()[-1]) if p.stdout.strip() else {}
    if p.returncode != 0:
        raise SystemExit(f"latagg-checkpoint {args[0]} failed: {reply or p.stderr[-400:]}")
    return reply


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seats", type=int, default=4)
    ap.add_argument("--seats-epoch", type=int, default=2, help="hand over at the first boundary from this epoch")
    ap.add_argument("--seats-height", type=int, default=None,
                    help="read the seats at this height instead of seats-epoch * E (the rotation stays "
                         "effective at seats-epoch; for a fixed validator set)")
    ap.add_argument("--ports", default="20000-24000")
    ap.add_argument("--phase-timeout", type=int, default=1800)
    ap.add_argument("--attempt-blocks", type=int, default=None,
                    help="blocks per attempt window (pinned in every member's config); default members_dev's")
    ap.add_argument("--attempt-start-slack", type=int, default=None,
                    help="blocks into a window an attempt may still start (pinned); default members_dev's")
    ap.add_argument("--max-attempts", type=int, default=None,
                    help="attempts per tower epoch (pinned); default members_dev's")
    ap.add_argument("--parallel", type=int, default=None, help="S attempts per MPC batch (members_dev --parallel)")
    ap.add_argument("--kappa-max", type=int, default=None, help="member-side attempt cap per mu")
    ap.add_argument("--window-deadline", action="store_true",
                    help="each phase ends with its attempt window (needs --block-seconds)")
    ap.add_argument("--block-seconds", type=float, default=None)
    ap.add_argument("--devnet", default=None, help="devnet.json from devnet.py: per-validator nodes")
    ap.add_argument("--work", default=None, help="with --devnet: the working directory (default TOWER_WORK)")
    ap.add_argument("--members-file", default=None,
                    help="fleet (step 5): members.json written by devnet_fleet.py configure, members across hosts; "
                         "keygen through it, then daemons for this host's members only (bootstrap.done marks it)")
    ap.add_argument("--resume", action="store_true",
                    help="the members exist and are keyed: skip setup and keygen, go on from the handover")
    a = ap.parse_args()
    own_rpc = {}
    if a.devnet:
        devnet = json.loads(pathlib.Path(a.devnet).read_text())
        os.environ.update(TOWER_CHAIN_ID=devnet["chain_id"], TOWER_EPOCH_LENGTH=str(devnet["epoch_length"]),
                          TOWER_SEED_HEX=devnet["seed_hex"], TOWER_RPC=devnet["adapters"]["0"],
                          TOWER_WORK=a.work or os.environ.get("TOWER_WORK", "/tmp/committee-work"))
        own_rpc = {devnet["validator_address"][n].upper(): url for n, url in devnet["adapters"].items()}
    if a.members_file:  # read the chain through member 0's own node (its tunnel on this host)
        m0cfg = json.loads((pathlib.Path(a.members_file).parent / "member-0.json").read_text())
        os.environ["TOWER_RPC"] = m0cfg["rpc"]
    chain, length = os.environ["TOWER_CHAIN_ID"], int(os.environ["TOWER_EPOCH_LENGTH"])
    work = pathlib.Path(os.environ["TOWER_WORK"]) / "committee"
    work.mkdir(parents=True, exist_ok=True)

    if a.resume:  # the members exist and are keyed (their seats were read at keygen)
        import member as MEMBER
        d = work / "members"
        m0 = MEMBER.Member(d / "member-0.json")
        pk = m0.key(m0.load(0))["public_key"]
        count = len(list(d.glob("member-*.json")))
        log(f"resume: {count} members keyed, key id {hashlib.sha3_256(pk).hexdigest()[:16]}..")
        return hand_over_and_serve(a, chain, length, work, d, [d / f"member-{i}.json" for i in range(count)], pk)

    # 1. the seats: the validator set at boundary h, once final
    # the seats: at the boundary by default; --seats-height reads them earlier (a fixed validator set
    # has the same seats at every height), so keygen need not wait a whole epoch
    h = a.seats_height if a.seats_height is not None else a.seats_epoch * length
    log(f"waiting for boundary h = {h} to be final (height {h + 2})")
    wait_height(h + 2, 3600)
    validators = validators_at(h)
    addresses = [v["address"] for v in validators]
    powers = [int(v["voting_power"]) for v in validators]
    log(f"validators at {h}: {len(validators)}, powers {powers}")

    # 2. one member per validator
    lo, hi = (int(x) for x in a.ports.split("-"))
    if a.members_file:
        import member as MEMBER
        d = pathlib.Path(a.members_file).parent
        n = sum(len(p) for p in MEMBER.floor_seats(powers, a.seats))
        relay = MS.MemberCommittee(pathlib.Path(a.members_file), n, 0, lo, hi, phase_timeout=a.phase_timeout,
                                   seats_height=h)
        t0 = time.time()
        key, _ = relay.dealerless_keygen()
        log(f"keygen {time.time() - t0:.0f} s (n = {n}): key id {hashlib.sha3_256(key['public_key']).hexdigest()[:16]}..")
        entries = json.loads(pathlib.Path(a.members_file).read_text())["members"]
        local = [d / e["config"] for e in entries if "ssh" not in e]
        return hand_over_and_serve(a, chain, length, work, d, local, key["public_key"])
    d = work / "members"
    rpc_args = ["--rpc", os.environ["TOWER_RPC"]]
    if own_rpc:  # each member reads its own validator's node
        missing = [x for x in addresses if x.upper() not in own_rpc]
        if missing:
            raise SystemExit(f"devnet.json has no node for validators {missing}")
        rpc_args = [x for i, addr in enumerate(addresses) for x in ("--rpc-of", f"{i}={own_rpc[addr.upper()]}")]
    subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d),
                    "--powers", ",".join(map(str, powers)), "--seats", str(a.seats), "--mpspdz", MPSPDZ,
                    "--ports", a.ports, "--finality", "dytallix", "--chain-id", chain, *rpc_args,
                    "--epoch-length", str(length), "--validator-addresses", ",".join(addresses),
                    "--phase-timeout", str(a.phase_timeout),
                    *(["--attempt-blocks", str(a.attempt_blocks)] if a.attempt_blocks else []),
                    *(["--attempt-start-slack", str(a.attempt_start_slack)] if a.attempt_start_slack is not None else []),
                    *(["--max-attempts", str(a.max_attempts)] if a.max_attempts else []),
                    *(["--window-deadline", "--block-seconds", str(a.block_seconds)] if a.window_deadline else []),
                    *(["--parallel", str(a.parallel)] if a.parallel else []),
                    *(["--kappa-max", str(a.kappa_max)] if a.kappa_max is not None else [])],
                   check=True)

    # 3. keygen through the setup relay
    t0 = time.time()
    import member as MEMBER
    n = sum(len(p) for p in MEMBER.floor_seats(powers, a.seats))  # seats per validator, rounded down
    relay = MS.MemberCommittee(d / "members.json", n, 0, lo, hi, phase_timeout=a.phase_timeout,
                               seats_height=h)
    key, _ = relay.dealerless_keygen()
    pk = key["public_key"]
    log(f"keygen {time.time() - t0:.0f} s: key id {hashlib.sha3_256(pk).hexdigest()[:16]}..")

    return hand_over_and_serve(a, chain, length, work, d, [d / f"member-{i}.json" for i in range(len(validators))], pk)


def hand_over_and_serve(a, chain, length, work, d, configs, pk):
    """Bootstrap, then one daemon per member config in `configs` (this host's members)."""
    # 4. bootstrap: the test committee hands over to the members' key, effective at h / E
    test = R.keygen_from_seed(bytes.fromhex(os.environ["TOWER_SEED_HEX"]))
    keys = query("/tower/keys")
    if keys["current_key_id_hex"].lower() != hashlib.sha3_256(test["public_key"]).hexdigest():
        raise SystemExit(f"the chain's current key {keys['current_key_id_hex']} is not the test committee key "
                         f"derived from TOWER_SEED_HEX (key derivation differs?)")
    effective = a.seats_epoch
    message = bytes.fromhex(cli("dytallix-rotation-message", "--chain-id", chain, "--effective-epoch", effective,
                                "--new-key", pk.hex())["message"])
    signature, _ = R.sign(test, message, os.urandom(32))
    built = cli("dytallix-assemble-rotation", "--chain-id", chain, "--effective-epoch", effective,
                "--new-key", pk.hex(), "--signer-key", test["public_key"].hex(), "--signature", signature.hex())
    tx = json.dumps({"type": "committee_rotation",
                     "envelope_base64": base64.b64encode(bytes.fromhex(built["encoded_hex"])).decode()}).encode()
    result = rpc("broadcast_tx_sync", tx="0x" + tx.hex())
    log(f"rotation to the members' key, effective epoch {effective}: code {result.get('code')} {result.get('log')}")
    deadline = time.time() + 600
    while (query("/tower/keys").get("pending") or {}).get("key_id_hex", "").lower() != hashlib.sha3_256(pk).hexdigest():
        if time.time() > deadline:
            raise SystemExit(f"the rotation is not pending after 600 s: {query('/tower/keys')}")
        time.sleep(3)
    log("rotation pending on the chain")
    (work / "bootstrap.done").write_text(pk.hex() + "\n")  # the fleet starts the other hosts' daemons

    # 5. the daemons, one per member on this host
    procs = []
    for config in configs:
        name = pathlib.Path(config).stem  # member-<i>
        out = open(work / f"daemon-{name}.log", "ab")
        procs.append(subprocess.Popen(
            [sys.executable, "-B", str(SCRIPTS / "tower_certifier.py"), "--config", str(config),
             "--metrics", str(work / f"metrics-{name}.jsonl"), "--retry-s", "2", "--poll-s", "2"],
            stdout=out, stderr=out))
    log(f"{len(procs)} tower-certifier daemons started")
    for p in procs:
        p.wait()
        log(f"daemon exited {p.returncode}")


if __name__ == "__main__":
    main()
