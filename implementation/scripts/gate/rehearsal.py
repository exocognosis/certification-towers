#!/usr/bin/env python3
"""Kill-gate rehearsal on one machine: separated members serve consecutive checkpoints.

DEVELOPMENT ONLY (members_dev.py validators stand in for a chain). It sets up members
with the given powers and seats, starts their epoch service (malicious-with-abort,
dealerless keygen), submits CERTS checkpoints at consecutive heights signed by every
validator, and summarises against the MVP gate conditions:
  * CERTS consecutive accepted certificates;
  * no manual intervention (automatic MPC retries are allowed and counted);
  * p95 seconds per certificate, compared with half of --epoch-seconds if given.

  rehearsal.py --out DIR --mpspdz MP-SPDZ_DIR [--powers 5,4,3,3] [--seats 15]
               [--certs 24] [--version 2] [--epoch-seconds S] [--port 31000] [--notify]

Writes DIR/summary.json and DIR/service.log; exit 0 iff every gate condition held.
"""
import argparse
import json
import math
import pathlib
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parents[2]
CS = REPO / "scripts" / "committee_signing"
ORCH = CS / "run_committee_signing.py"
MEMBERS_DEV = CS / "members_dev.py"
CHAIN = "members-dev-chain"


def floor_seats(weights, seats):
    return [w * seats // sum(weights) for w in weights]  # member.floor_seats


def p95(values):
    s = sorted(values)
    return s[max(0, math.ceil(0.95 * len(s)) - 1)] if s else None


def notify(text):
    subprocess.run(["osascript", "-e",
                    f'display notification "{text}" with title "Gate rehearsal" sound name "Glass"'],
                   capture_output=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    ap.add_argument("--mpspdz", required=True)
    ap.add_argument("--powers", default="5,4,3,3")
    ap.add_argument("--seats", type=int, default=15)
    ap.add_argument("--certs", type=int, default=24)
    ap.add_argument("--version", type=int, default=2)
    ap.add_argument("--epoch-seconds", type=float, default=None)
    ap.add_argument("--port", type=int, default=31000)
    ap.add_argument("--request-retries", type=int, default=2)
    ap.add_argument("--parallel", type=int, default=1,
                    help="S signing attempts per MPC batch (members_dev.py setup --parallel)")
    ap.add_argument("--notify", action="store_true")
    ap.add_argument("--prepared", action="store_true",
                    help="OUT already holds a members_dev.py setup (e.g. members on other hosts); skip setup")
    args = ap.parse_args()

    d = pathlib.Path(args.out).resolve()
    d.mkdir(parents=True, exist_ok=args.prepared)
    weights = [int(w) for w in args.powers.split(",")]
    split = floor_seats(weights, args.seats)
    parties = sum(split)
    signers = ",".join(str(i) for i in range(len(weights)))
    started = time.time()
    summary = {"powers": weights, "seats": split, "parties": parties, "certs_target": args.certs,
               "version": args.version, "request_retries": args.request_retries,
               "parallel": args.parallel}

    def finish(ok, why):
        summary.update({"ok": ok, "result": why, "wall_seconds": round(time.time() - started, 1)})
        (d / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
        print(json.dumps(summary), flush=True)
        if args.notify:
            notify(("PASS: " if ok else "FAIL: ") + why)
        sys.exit(0 if ok else 1)

    if args.prepared:
        if not (d / "members.json").exists():
            finish(False, "--prepared: no members.json in OUT")
    else:
        p = subprocess.run([sys.executable, MEMBERS_DEV, "setup", d, "--powers", args.powers,
                            "--seats", str(args.seats), "--mpspdz", args.mpspdz,
                            "--ports", f"{args.port}-{args.port + 4000}",
                            "--certificate-version", str(args.version), "--parallel", str(args.parallel)],
                           cwd=REPO, capture_output=True, text=True)
        (d / "setup.log").write_text(p.stdout + p.stderr)
        if p.returncode != 0:
            finish(False, "members_dev.py setup failed (setup.log)")

    log = (d / "service.log").open("w")
    svc = d / "svc"
    proc = subprocess.Popen(
        [sys.executable, ORCH, "--members", d / "members.json", "--parties", str(parties),
         "--service-dir", svc, "--chain-id", CHAIN, "--epoch", "0",
         "--validator-set", d / "validator-set.json", "--port", str(args.port),
         "--port-max", str(args.port + 4000), "--service-idle-timeout", "7200",
         "--request-retries", str(args.request_retries),
         "--report", d / "report.json", "--certificate-version", str(args.version)],
        cwd=REPO, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    while not (svc / "public_key.hex").exists():
        if proc.poll() is not None:
            finish(False, f"service exited before keygen finished (code {proc.returncode})")
        time.sleep(2)
    summary["keygen_seconds"] = round(time.time() - started, 1)

    # every request up front: the service takes them in name order, one at a time
    for i in range(args.certs):
        name = f"{i:03d}-checkpoint"
        p = subprocess.run([sys.executable, MEMBERS_DEV, "submit", d, svc, name, "checkpoint",
                            str(100 * (i + 1)), "--signers", signers,
                            "--certificate-version", str(args.version)],
                           cwd=REPO, capture_output=True, text=True)
        if p.returncode != 0:
            proc.terminate()
            finish(False, f"submit {name} failed: {p.stderr.strip()[-300:]}")
    (svc / "stop").touch()  # ends the epoch once the inbox is empty
    code = proc.wait()

    entries = [json.loads((svc / "out" / f"{i:03d}-checkpoint.json").read_text())
               if (svc / "out" / f"{i:03d}-checkpoint.json").exists() else {}
               for i in range(args.certs)]
    accepted = [e.get("accepted") is True and e.get("certificate_verify") is True for e in entries]
    consecutive = next((i for i, a in enumerate(accepted) if not a), len(accepted))
    seconds = [e["seconds"] for e in entries if "seconds" in e]
    summary.update({
        "service_exit": code,
        "accepted": sum(accepted), "consecutive_from_start": consecutive,
        "retried_requests": sum(1 for e in entries if e.get("tries", 1) > 1),
        "attempts": [e.get("attempts") for e in entries],
        "seconds": seconds, "p50_seconds": sorted(seconds)[len(seconds) // 2] if seconds else None,
        "p95_seconds": p95(seconds), "max_seconds": max(seconds) if seconds else None,
    })
    conditions = {"consecutive": consecutive == args.certs, "service_clean": code == 0}
    if args.epoch_seconds:
        conditions["p95_within_half_epoch"] = (summary["p95_seconds"] or math.inf) <= args.epoch_seconds / 2
    summary["conditions"] = conditions
    ok = all(conditions.values())
    finish(ok, f"{consecutive}/{args.certs} consecutive, p95 {summary['p95_seconds']} s")


if __name__ == "__main__":
    main()
