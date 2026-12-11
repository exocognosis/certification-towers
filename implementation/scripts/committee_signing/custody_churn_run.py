#!/usr/bin/env python3
"""Custody tree -> churn -> handover -> committee signing, end to end.

A trusted dealer deals an ML-DSA-65 key's (s1, s2) down a custody tree
(custody.py; one leaf per validator). Then, epoch by epoch:

  churn     (epochs >= 1) validators are replaced with replace_leaf; for each
            replacement every share is compared before and after, so the number
            of validators whose share changed is measured, not assumed (the claim:
            the k_L holders of one bottom gadget);
  stale     (epochs >= 1) a handover in which one departed validator deals with
            its old share: the committee's in-MPC key check must reject it;
  handover  a minimal authorized set of custody validators, chosen to include
            the new holders, reshares to the committee: dealer a splits
            Lambda_a * share_a into n additive sub-shares, and phase `handover`
            checks the key against the public t inside the MPC before storing it;
  sign      the committee signs "checkpoint epoch <e>" (phases a and b, random
            mode), and the signature is verified with the Python FIPS 204
            reference and the RustCrypto verifier against the original public key.

The custody tree never reconstructs the key and the orchestrator never sees it
after the dealing. Scope (internal, unreviewed): one host; the dealers are
simulated in this process and reshare in the clear to the members' input files,
as handover.py does; the designated dealer set is revealed to the committee; no
dealer verification or failed-dealer recovery (roadmap M4); one committee at a
time, so replacements happen between signing epochs (overlap is M5).

  custody_churn_run.py --mpspdz DIR [--parties 3] [--shape 9,5,3] [--epochs 3]
                       [--per-epoch 2] [--protocol atlas-party.x] [--report PATH]
"""
import argparse
import hashlib
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import time
import types

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import custody as C  # noqa: E402
import run_committee_signing as RCS  # noqa: E402

R, H = RCS.R, RCS.H


def stored_key_bytes(committee):
    """Largest prime-field persistence file of any party. MP-SPDZ writes a 30-byte header
    even when nothing is stored; the key's 2,816 shares take 22,528 bytes more."""
    files = (committee.root / "Persistence").glob("Transactions-P*.data")
    return max((p.stat().st_size for p in files), default=0)


def key_stored(committee):
    return stored_key_bytes(committee) >= H.KEY_LEN


def handover(committee, shape, shares, key, parties, prefer=(), stale=None):
    """One handover from the custody tree. stale: {leaf: old share} dealt instead.

    The committee's stored key is wiped first, so a later signature can only come
    from a key that this handover stored."""
    committee.scrub()
    assert stored_key_bytes(committee) == 0, "stored key survived the scrub"
    coeffs = C.composition(shape, set(range(shape.leaves)), prefer)
    dealers = {a for a, _ in coeffs}
    missing = [p for p in prefer if p not in dealers]
    assert not missing, f"preferred leaves {missing} not in the dealer set"
    dealings = {a: shares[a] for a in dealers}
    if stale:
        dealings.update(stale)
    members = C.reshare(dealings, coeffs, parties)
    out = committee.run("handover", "random", {p: members[p] for p in range(parties)}, H.public_t(key))
    del members, dealings
    residual = RCS.parse_vector(out, "handover_residual")
    accepted = int(re.search(r"^handover_accept (-?\d+)", out, re.M).group(1)) == 1
    return {"dealers": len(dealers), "accepted": accepted, "key_stored": key_stored(committee),
            "stored_key_bytes": stored_key_bytes(committee),
            "residual_nonzero": sum(1 for v in residual if v),
            "wall_s": committee.measurements[-1]["wall_s"], "rounds": committee.measurements[-1]["rounds"]}


def sign(committee, args, key, epoch):
    message = f"checkpoint epoch {epoch}".encode()
    sign_args = types.SimpleNamespace(mode="random", max_attempts=args.max_attempts, debug=False)
    t0 = time.time()
    signature, attempts = RCS.sign_message(committee, sign_args, key, message, os.urandom(32), None)
    if signature is None:
        return {"message": message.decode(), "accepted": False, "attempts": len(attempts)}
    rust = subprocess.run([str(RCS.REFERENCE_CLI), "verify", "--public-key", key["public_key"].hex(),
                           "--message", message.hex(), "--signature", signature.hex()],
                          capture_output=True, text=True)
    return {"message": message.decode(), "accepted": True, "attempts": len(attempts),
            "python_verify": R.verify(key["public_key"], message, signature),
            "rustcrypto_verify": rust.returncode == 0,
            "message_hex": message.hex(), "signature": signature.hex(),
            "signature_sha256": hashlib.sha256(signature).hexdigest(),
            "wall_s": round(time.time() - t0, 1)}


def git(path):
    try:
        out = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], capture_output=True, text=True)
        dirty = subprocess.run(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"],
                               capture_output=True, text=True).stdout.strip()
        return out.stdout.strip() + ("-dirty" if dirty else "") if out.returncode == 0 else None
    except OSError:
        return None


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz", required=True)
    ap.add_argument("--parties", type=int, default=3)
    ap.add_argument("--protocol", default="atlas-party.x")
    ap.add_argument("--shape", default="9,5,3", help="custody-tree arities, root first (paper: 45,45,5)")
    ap.add_argument("--epochs", type=int, default=3, help="signing epochs after epoch 0")
    ap.add_argument("--per-epoch", type=int, default=2, help="validators replaced per epoch")
    ap.add_argument("--seed", default=None)
    ap.add_argument("--max-attempts", type=int, default=40)
    ap.add_argument("--port", type=int, default=24000)
    ap.add_argument("--port-max", type=int, default=None)
    ap.add_argument("--reuse-compiled", action="store_true")
    ap.add_argument("--no-stale-check", action="store_true")
    ap.add_argument("--churn-seed", default=None,
                    help="hex seed for the dealing, the replacements and the resharing (default: random); "
                         "the committee's MPC randomness is not seeded")
    ap.add_argument("--report", default=None)
    args = ap.parse_args(argv)
    shape = C.Shape(int(a) for a in args.shape.split(","))
    seed = bytes.fromhex(args.seed) if args.seed else os.urandom(32)
    churn_seed = bytes.fromhex(args.churn_seed) if args.churn_seed else os.urandom(32)
    C.seed(churn_seed)
    t_start = time.time()

    dealt = json.loads(RCS.sh([str(RCS.REFERENCE_CLI), "keygen", "--seed", seed.hex()]))
    key = R.keygen_from_seed(seed)
    assert key["public_key"].hex() == dealt["public_key"], "Python and Rust keys differ"
    secret = RCS.flatten(dealt["s1"]) + RCS.flatten(dealt["s2"])
    del dealt
    t0 = time.time()
    shares = C.deal(shape, secret)
    deal_s = round(time.time() - t0, 1)
    del secret  # from here on the key exists only as custody shares and committee shares
    print(f"custody tree {shape.arities}: {shape.leaves} validators, gadgets of {shape.leaf_arity}, "
          f"minimal dealer set {shape.minimal_size()}; dealt in {deal_s} s; "
          f"public key sha256 {hashlib.sha256(key['public_key']).hexdigest()[:16]}", flush=True)

    committee = RCS.Committee(args.mpspdz, args.parties, args.protocol, False, args.port,
                              RCS.DEFAULT_BATCH_SIZE, None, "parity", args.port_max, args.reuse_compiled, 1)
    committee.compile(key["a_hat"], [("handover", "random"), ("b", "random"), ("a", "random")])
    report = {"run": "custody-churn-committee", "label": "internal, unreviewed; one host; simulated dealers",
              "shape": shape.arities, "validators": shape.leaves, "leaf_arity": shape.leaf_arity,
              "parties": args.parties, "protocol": args.protocol, "public_key": key["public_key"].hex(),
              "deal_s": deal_s, "key_seed": seed.hex(), "churn_seed": churn_seed.hex(),
              "repo_commit": git(RCS.REPO), "mpspdz_commit": git(committee.root),
              "command": " ".join(sys.argv), "epochs": []}
    ok = True
    rng = random.Random(churn_seed)
    try:
        for epoch in range(args.epochs + 1):
            row = {"epoch": epoch, "replaced": [], "shares_changed": []}
            if epoch:
                row["replaced"] = rng.sample(range(shape.leaves), args.per_epoch)
                old = {}
                for leaf in row["replaced"]:
                    before = C.fingerprints(shares)
                    old[leaf] = shares[leaf]
                    touched, _ = C.replace_leaf(shape, shares, leaf)
                    after = C.fingerprints(shares)
                    changed = [i for i in range(shape.leaves) if after[i] != before[i]]
                    assert set(changed) <= set(touched) and leaf in changed
                    row["shares_changed"].append(len(changed))
                if not args.no_stale_check:
                    leaf = row["replaced"][0]
                    row["stale_handover"] = handover(committee, shape, shares, key, args.parties,
                                                     prefer=[leaf], stale={leaf: old[leaf]})
                    print(f"epoch {epoch}: stale share of departed validator {leaf}: "
                          f"accepted={row['stale_handover']['accepted']}", flush=True)
                del old
            row["handover"] = handover(committee, shape, shares, key, args.parties, prefer=row["replaced"])
            row["sign"] = sign(committee, args, key, epoch) if row["handover"]["accepted"] else None
            s = row["sign"] or {}
            stale_row = row.get("stale_handover", {})
            row["ok"] = (row["handover"]["accepted"] and row["handover"]["key_stored"]
                         and not stale_row.get("key_stored", False) and s.get("python_verify") is True
                         and s.get("rustcrypto_verify") is True
                         and all(c <= shape.leaf_arity for c in row["shares_changed"])
                         and not row.get("stale_handover", {}).get("accepted", False))
            ok &= row["ok"]
            report["epochs"].append(row)
            print(f"epoch {epoch}: replaced {len(row['replaced'])}, shares changed {row['shares_changed']} "
                  f"of {shape.leaves}; handover from {row['handover']['dealers']} validators "
                  f"accepted={row['handover']['accepted']}; committee signature verified "
                  f"(python={s.get('python_verify')}, rustcrypto={s.get('rustcrypto_verify')}) "
                  f"after {s.get('attempts')} attempts", flush=True)
    finally:
        committee.scrub()
    report["measurements"] = committee.measurements
    report["all_checks_passed"] = ok
    report["wall_s"] = round(time.time() - t_start, 1)
    print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED", flush=True)
    if args.report:
        pathlib.Path(args.report).write_text(json.dumps(report, indent=1))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
