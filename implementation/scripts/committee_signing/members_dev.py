#!/usr/bin/env python3
"""Development helpers for separated committee members (member.py, members.py).

DEVELOPMENT ONLY: the validators here are `latagg-checkpoint dev-keygen` keys from fixed
seeds, and one process signs their finality votes. It stands in for a chain.

  members_dev.py setup DIR --powers 3,2,2 --seats 7 --mpspdz MP-SPDZ_DIR
                 [--address 127.0.0.1] [--address-of 1=192.168.1.20] [--ports 20000-29999]
                 [--remote 1=user@host:/path/member-1.json] [--parallel S] [--batches B]
                 [--finality dytallix --rpc URL --epoch-length E --validator-addresses A,B,..
                  [--rotation-key-source incoming-quorum] [--roster-from OTHER_DIR]]
      writes DIR/validator-set.json, DIR/seeds.json, DIR/member-<i>.json for every
      validator, and DIR/members.json. Members are local unless --remote moves member i to
      an ssh host; copy member-<i>.json and validator-set.json there, and set its "mpspdz"
      and "state" for that host. Members on this machine compile one at a time.

  members_dev.py submit DIR SERVICE_DIR NAME checkpoint HEIGHT --signers 0,1,2
  members_dev.py submit DIR SERVICE_DIR NAME rotation NEW_KEY_SEED --signers 0,1,2
      builds the request's signing message under the epoch key (SERVICE_DIR/public_key.hex),
      has the given validators vote on it, and drops the request into SERVICE_DIR/inbox

  members_dev.py submit DIR SERVICE_DIR NAME rotation --effective-epoch E --incoming-epoch I
                 --new-key-from INCOMING_SERVICE_DIR
      dytallix finality (Plan 2 Task 6): the request names only the effective epoch, the new
      key (INCOMING_SERVICE_DIR/public_key.hex, the incoming committee's keygen) and the MPC
      epoch of that keygen; members check it against their own node and own incoming state,
      sign committee-rotation/v1 and submit the 5,302 B rotation themselves. No votes.
"""
import argparse
import json
import os
import pathlib
import secrets
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_committee_signing as RCS  # noqa: E402

CHAIN = "members-dev-chain"


def cli(*args):
    p = subprocess.run([str(RCS.CHECKPOINT_CLI), *map(str, args)], capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(f"latagg-checkpoint {args[0]}: {p.stderr.strip()}")
    return p.stdout.strip().splitlines()[-1]


def setup(args):
    out = pathlib.Path(args.dir)
    out.mkdir(parents=True, exist_ok=True)
    powers = [int(p) for p in args.powers.split(",")]
    seeds = ["%02x" % (0xB0 + i) * 32 for i in range(len(powers))]
    keys = [cli("dev-keygen", "--seed", s) for s in seeds]
    (out / "validator-set.json").write_text(json.dumps(
        {"validators": [{"public_key": k, "power": p} for k, p in zip(keys, powers)]}))
    (out / "seeds.json").write_text(json.dumps(seeds))
    lo, hi = (int(x) for x in args.ports.split("-"))
    remote = dict(r.split("=", 1) for r in args.remote)
    address_of = dict(r.split("=", 1) for r in args.address_of)
    chain = args.chain_id or CHAIN
    rpc_of = dict(r.split("=", 1) for r in args.rpc_of)
    if args.finality == "dytallix":
        # checked before anything is written
        if args.epoch_length is None or (not args.rpc and len(rpc_of) < len(powers)):
            raise SystemExit("--finality dytallix needs --epoch-length, and --rpc unless --rpc-of "
                             "names every member")
        validator_addresses = (args.validator_addresses or "").split(",")
        if len(validator_addresses) != len(powers) or not all(validator_addresses):
            raise SystemExit("--finality dytallix needs --validator-addresses, one per validator in "
                             "the node's order (P2-R66: members find their seats by address)")
    if args.roster_from:
        # Task 7 step 6: another setup's roster and roster keys (it may pin more validators, a
        # joiner among them), so two committees check authorisations against the same keys
        src = pathlib.Path(args.roster_from)
        roster = json.loads((src / "roster.json").read_text())
        if len(roster["validators"]) < len(powers):
            raise SystemExit(f"--roster-from {src} pins {len(roster['validators'])} validators, "
                             f"fewer than {len(powers)}")
        for e in roster["validators"]:
            path = out / f"roster-key-{e['validator_index']}"
            path.unlink(missing_ok=True)
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(fd, "w") as fh:
                fh.write((src / f"roster-key-{e['validator_index']}").read_text())
        (out / "roster.json").write_text(json.dumps(roster, indent=1))
    elif args.finality == "dytallix" or args.roster:
        # pinned roster (P2-R45/R55): one ML-DSA-65 roster key per validator, DEVELOPMENT ONLY seeds
        import mldsa65_ref as R
        entries = []
        for i in range(len(powers)):
            seed = secrets.token_bytes(32)
            path = out / f"roster-key-{i}"
            path.unlink(missing_ok=True)
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)  # never world-readable
            with os.fdopen(fd, "w") as fh:
                fh.write(seed.hex())
            entries.append({"validator_index": i, "address": address_of.get(str(i), args.address),
                            "roster_public_key": R.keygen_from_seed(seed)["public_key"].hex()})
            if args.finality == "dytallix":
                entries[-1]["validator_address"] = validator_addresses[i]  # P2-R67: pinned by address
        (out / "roster.json").write_text(json.dumps({"validators": entries}, indent=1))
    members = []
    for i in range(len(powers)):
        cfg = {"validator_index": i, "validator_set": "validator-set.json", "seats": args.seats,
               "chain_id": chain, "address": address_of.get(str(i), args.address), "mpspdz": str(pathlib.Path(args.mpspdz).resolve()),
               "state": f"member-{i}-state", "protocol": args.protocol,
               "port_min": lo, "port_max": hi, "finality": args.finality,
               "require_floor_guarantee": args.seats > 3 * len(powers),
               "certificate_version": 2 if args.finality == "dytallix" else args.certificate_version}
        if args.finality == "dytallix" or args.roster:
            cfg.update({"roster": "roster.json", "roster_key": f"roster-key-{i}"})
        if args.finality == "dytallix":
            cfg.update({"rpc": rpc_of.get(str(i), args.rpc), "epoch_length": args.epoch_length,
                        # P2-R39 own-keygen: a rotation's new key is this member's own incoming key;
                        # P2-R67 incoming-quorum: it comes with incoming validators' authorisations
                        "rotation_key_source": args.rotation_key_source,
                        # pinned alike in every member, so that daemons agree on attempt slots
                        "max_attempts": args.max_attempts, "attempt_blocks": args.attempt_blocks,
                        "attempt_start_slack": args.attempt_start_slack, "phase_timeout_s": args.phase_timeout,
                        "validator_address": validator_addresses[i]})
        if args.kappa_max is not None:  # member-side attempt cap per mu (member.py; default 512)
            cfg["kappa_max"] = args.kappa_max
        if args.window_deadline:  # opt-in: each phase ends with its attempt window (tower_certifier)
            cfg.update({"window_deadline": True, "block_seconds": args.block_seconds})
        if args.parallel > 1:
            cfg["parallel"] = args.parallel  # S attempts per MPC batch
        if args.batches > 1:
            cfg["batches"] = args.batches  # independent S-attempt batches per window (P2-R89)
        (out / f"member-{i}.json").write_text(json.dumps(cfg, indent=1))
        if str(i) in remote:
            target, _, path = remote[str(i)].partition(":")
            members.append({"config": path, "ssh": target})
        else:
            members.append({"config": f"member-{i}.json"})
    # members sharing this machine compile one at a time (a phase a compile peaks near 4 GB)
    local = sum(1 for m in members if "ssh" not in m)
    (out / "members.json").write_text(json.dumps(
        {"serial_prepare": local > 1, "members": members}, indent=1))
    print(json.dumps({"dir": str(out), "validators": len(powers), "seats": args.seats,
                      "chain_id": chain, "finality": args.finality}))


def drop(svc, name, req):
    inbox = svc / "inbox"
    inbox.mkdir(parents=True, exist_ok=True)
    tmp = inbox / f".{name}.tmp"
    tmp.write_text(json.dumps(req))
    os.replace(tmp, inbox / f"{name}.json")
    print(f"submitted {name}")


def submit(args):
    d, svc = pathlib.Path(args.dir), pathlib.Path(args.service_dir)
    finality = json.loads((d / "member-0.json").read_text()).get("finality", "mldsa-votes")
    if finality == "dytallix":
        if args.kind != "rotation":
            raise SystemExit("dytallix checkpoints carry the node's block data: write the request "
                             "from the node (members derive the message themselves)")
        if None in (args.effective_epoch, args.incoming_epoch, args.new_key_from) or args.arg:
            raise SystemExit("a dytallix rotation needs --effective-epoch, --incoming-epoch and "
                             "--new-key-from, and no seed")
        new_pk = (pathlib.Path(args.new_key_from) / "public_key.hex").read_text().strip()
        return drop(svc, args.name, {"type": "rotation", "effective_epoch": args.effective_epoch,
                                     "new_public_key": new_pk, "incoming_epoch": args.incoming_epoch})
    if args.arg is None or args.signers is None:
        raise SystemExit("needs the height or seed argument and --signers")
    seeds = json.loads((d / "seeds.json").read_text())
    vs = d / "validator-set.json"
    set_hash = cli("validator-set-hash", "--validator-set", vs)
    pk = (svc / "public_key.hex").read_text().strip()
    epoch = args.epoch
    if args.kind == "checkpoint":
        block = secrets.token_hex(32)
        if args.certificate_version == 2:
            # version 2: validators vote on the checkpoint itself, not on a message naming
            # the vote root (which their votes determine)
            msg = cli("vote-message", "--chain-id", CHAIN, "--epoch", epoch, "--height", args.arg,
                      "--block-hash", block, "--validator-set-hash", set_hash)
        else:
            msg = cli("message", "--chain-id", CHAIN, "--epoch", epoch, "--height", args.arg,
                      "--block-hash", block, "--validator-set-hash", set_hash, "--public-key", pk)
        req = {"type": "checkpoint", "height": int(args.arg), "block_hash": block}
    else:
        new_pk = cli("dev-keygen", "--seed", args.arg)
        msg = cli("rotation-message", "--chain-id", CHAIN, "--from-epoch", epoch, "--old-public-key",
                  pk, "--new-public-key", new_pk, "--new-validator-set-hash", set_hash)
        req = {"type": "rotation", "new_public_key": new_pk, "new_validator_set_hash": set_hash}
    req["finality_proof"] = {"votes": [
        {"index": i, "signature": cli("dev-sign", "--seed", seeds[i], "--message", msg)}
        for i in sorted(int(s) for s in args.signers.split(","))]}
    drop(svc, args.name, req)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    s = sub.add_parser("setup")
    s.add_argument("dir")
    s.add_argument("--powers", required=True)
    s.add_argument("--seats", type=int, required=True)
    s.add_argument("--mpspdz", required=True)
    s.add_argument("--address", default="127.0.0.1")
    s.add_argument("--ports", default="20000-29999")  # below the ephemeral range (member.py)
    s.add_argument("--protocol", default="malicious-atlas-party.x")
    s.add_argument("--finality", choices=["mldsa-votes", "dytallix"], default="mldsa-votes")
    s.add_argument("--chain-id", default=None, help=f"default {CHAIN}")
    s.add_argument("--rpc", default=None, help="dytallix: every member's node RPC (or --rpc-of)")
    s.add_argument("--rpc-of", action="append", default=[], help="dytallix: I=URL for member I")
    s.add_argument("--epoch-length", type=int, default=None, help="dytallix: the chain's tower epoch length")
    s.add_argument("--validator-addresses", default=None,
                   help="dytallix: comma-separated validator addresses, one per power, in the node's order")
    s.add_argument("--rotation-key-source", choices=["own-keygen", "incoming-quorum"], default="own-keygen",
                   help="dytallix: how members accept a rotation's new key (P2-R39, P2-R67)")
    s.add_argument("--max-attempts", type=int, default=64, help="dytallix daemon: attempts per tower epoch")
    s.add_argument("--attempt-blocks", type=int, default=150,
                   help="dytallix daemon: blocks per attempt window (more than one attempt lasts)")
    s.add_argument("--attempt-start-slack", type=int, default=2,
                   help="dytallix daemon: an attempt starts only in its window's first blocks")
    s.add_argument("--phase-timeout", type=int, default=3600, help="dytallix daemon: seconds per MPC phase")
    s.add_argument("--kappa-max", type=int, default=None,
                   help="member-side attempt cap per mu (default: member.py's DEFAULT_KAPPA_MAX)")
    s.add_argument("--window-deadline", action="store_true",
                   help="dytallix daemon: a phase ends with its attempt window, not after --phase-timeout")
    s.add_argument("--block-seconds", type=float, default=None,
                   help="dytallix daemon: the chain's block time, for --window-deadline")
    s.add_argument("--roster-from", default=None,
                   help="reuse DIR's roster.json and roster keys (it may pin more validators)")
    s.add_argument("--roster", action="store_true",
                   help="pin a roster and sign enroll statements under any finality (dytallix always does)")
    s.add_argument("--certificate-version", type=int, choices=[1, 2], default=1)
    s.add_argument("--parallel", type=int, default=1,
                   help="S signing attempts per MPC batch (a power of 2; 1 is sequential)")
    s.add_argument("--batches", type=int, default=1,
                   help="independent S-attempt MPC batches per signing window, run at once (P2-R89)")
    s.add_argument("--remote", action="append", default=[],
                   help="I=user@host:/path/member-I.json: member I runs on that host, over ssh")
    s.add_argument("--address-of", action="append", default=[],
                   help="I=ADDRESS: the address other members reach member I at (default --address)")
    q = sub.add_parser("submit")
    q.add_argument("dir")
    q.add_argument("service_dir")
    q.add_argument("name")
    q.add_argument("kind", choices=["checkpoint", "rotation"])
    q.add_argument("arg", nargs="?", default=None,
                   help="checkpoint height, or the new epoch key's dev seed (hex); not for dytallix")
    q.add_argument("--signers", default=None)
    q.add_argument("--effective-epoch", type=int, default=None, help="dytallix rotation")
    q.add_argument("--incoming-epoch", type=int, default=None, help="dytallix rotation: the keygen's MPC epoch")
    q.add_argument("--new-key-from", default=None, help="dytallix rotation: the incoming SERVICE_DIR")
    q.add_argument("--epoch", type=int, default=0)
    q.add_argument("--certificate-version", type=int, choices=[1, 2], default=1)
    args = ap.parse_args()
    (setup if args.command == "setup" else submit)(args)


if __name__ == "__main__":
    main()
