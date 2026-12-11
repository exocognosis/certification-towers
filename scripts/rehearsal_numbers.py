#!/usr/bin/env python3
"""Numbers from the Mac kill-gate rehearsal runs (scripts/gate/rehearsal.py summaries).

Kept apart from paper_numbers.py, which takes no simulation input: this script
reduces measured runs to the few values that paper_numbers.py lists in MEASURED.

Run:  python3 -I rehearsal_numbers.py --run LABEL:DELAY_MS:DIR [--run ...] [--base LABEL]

DIR is a rehearsal output directory with summary.json, or a Hetzner fleet run directory
(data/gate-fleet/RUN, as `fleet.py collect` leaves it): summary.json is then
read from out/host0.tgz without extracting anything, and fleet.json's host types and locations
are reported. For a fleet run, DELAY_MS is the measured one-way latency between the hosts
(half the ping RTT; fsn1 <-> ash measured 49.7 ms on 2026-11-10), not a configured delay.

DELAY_MS is the one-way loopback delay the run used (summary.json does not record
it). --base names the zero-delay run with the same S used to isolate the delay
cost; default: the first run with DELAY_MS = 0.

Per run it prints: certificates, attempts, acceptance p = certs / attempts (geometric
MLE: each certificate's attempt count ends at its first accept) with a Wilson 95%
interval, seconds per attempt and per batch (batch = ceil(attempts / S)), p50, p95,
max, the p95 <= epoch/2 condition, and, against the base, extra seconds per attempt
and delta per round given a round count R (fit of paper_numbers.MEASURED).
"""
import argparse, json, os, sys, tarfile
from math import ceil, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from paper_numbers import MEASURED  # noqa: E402


def wilson(k, n, z=1.96):
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return c - h, c + h


def rounds_fit(n):
    a, b = MEASURED["MA_rounds_fit"]
    return a + b * n


FLEET_SUMMARY = "root/gate-run/summary.json"


def read_summary(path):
    """summary.json of a rehearsal dir, or of a fleet run (from out/host0.tgz), and the fleet hosts."""
    path = os.path.expanduser(path)
    direct = os.path.join(path, "summary.json")
    if os.path.exists(direct):
        return json.load(open(direct)), None
    extracted = os.path.join(path, "out", "h0", "root", "gate-run", "summary.json")
    if os.path.exists(extracted):  # data/gate-fleet/RUN in this repo: summary pre-extracted
        s = json.load(open(extracted))
    else:
        s = None
    tgz = os.path.join(path, "out", "host0.tgz")
    if s is None and not os.path.exists(tgz):
        raise SystemExit(f"{path}: no summary.json and no out/host0.tgz")
    if s is None:
        with tarfile.open(tgz, "r:gz") as tf:
            s = json.load(tf.extractfile(tf.getmember(FLEET_SUMMARY)))
    hosts = None
    fj = os.path.join(path, "fleet.json")
    if os.path.exists(fj):
        st = json.load(open(fj))
        hosts = [f"{h.get('location')}:{h.get('type', st.get('type'))}" + (" (adopted)" if h.get("adopted") else "")
                 for h in st.get("hosts", [])] + [f"external:{e.get('ip')}" for e in st.get("externals", [])]
    return s, hosts


def load(spec):
    label, delay, path = spec.split(":", 2)
    s, hosts = read_summary(path)
    S = s.get("parallel") or 1
    att, sec = s["attempts"], s["seconds"]
    certs, total = len(att), sum(att)
    batches = sum(ceil(a / S) for a in att)
    return {
        "label": label, "delay_ms": float(delay), "S": S, "n": s["parties"],
        "certs": certs, "attempts": total, "batches": batches,
        "p": certs / total, "p_ci": wilson(certs, total),
        "s_per_attempt": sum(sec) / total, "s_per_batch": sum(sec) / batches,
        "p50": s["p50_seconds"], "p95": s["p95_seconds"], "max": s["max_seconds"],
        "keygen": s["keygen_seconds"], "conditions": s.get("conditions", {}),
        "ok": s.get("ok"), "hosts": hosts,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", action="append", required=True, help="LABEL:DELAY_MS:DIR")
    ap.add_argument("--base", help="label of the zero-delay reference run")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--epoch-seconds", type=float, help="only to print the p95 limit")
    ap.add_argument("--rounds", type=float,
                    help="rounds per attempt measured in the run's logs (phase a + b); default: "
                         "the desktop audit-mode fit, extrapolated below n=63")
    a = ap.parse_args()
    runs = [load(r) for r in a.run]
    bases = {r["S"]: r for r in runs if r["delay_ms"] == 0}
    if a.base:
        b = next(r for r in runs if r["label"] == a.base)
        bases = {**bases, **{r["S"]: b for r in runs if r["S"] not in bases}}
    for r in runs:
        b = bases.get(r["S"])
        if r["delay_ms"] and b:
            extra = r["s_per_attempt"] - b["s_per_attempt"]
            if r["S"] > 1:  # a batch runs S attempts at once: delay cost is per batch
                extra = r["s_per_batch"] - b["s_per_batch"]
            R = a.rounds or rounds_fit(r["n"])
            r["extra_s"] = extra
            r["delta_per_round"] = extra / (R * r["delay_ms"] / 1000)
            r["R_fit"] = R
    # pooled acceptance over the S=1 runs only: at S>1 how the harness counts attempts
    # in the accepting batch (all S, or up to the first accept) is unverified, so
    # certs/attempts there is not a clean geometric MLE.
    one = [r for r in runs if r["S"] == 1]
    k, n = sum(r["certs"] for r in one), sum(r["attempts"] for r in one)
    pooled = None if not n else {"certs": k, "attempts": n, "p": k / n, "p_ci": wilson(k, n),
                                 "paper_AccMeas": MEASURED["accept_rate"]}
    if a.json:
        print(json.dumps({"runs": runs, "pooled": pooled}, indent=1))
        return
    for r in runs:
        lo, hi = r["p_ci"]
        print(f"{r['label']}: n={r['n']} S={r['S']} delay={r['delay_ms']:.0f}ms "
              f"certs={r['certs']} attempts={r['attempts']} batches={r['batches']}")
        if r["hosts"]:
            print(f"  hosts: {', '.join(r['hosts'])}")
        print(f"  p={r['p']:.3f} [{lo:.3f}, {hi:.3f}]  s/attempt={r['s_per_attempt']:.1f} "
              f"s/batch={r['s_per_batch']:.1f}  p50={r['p50']:.0f} p95={r['p95']:.0f} "
              f"max={r['max']:.0f}  keygen={r['keygen']:.0f}")
        if "delta_per_round" in r:
            print(f"  extra {r['extra_s']:.1f} s per {'batch' if r['S'] > 1 else 'attempt'} "
                  f"over R={r['R_fit']:.0f} ({'measured' if a.rounds else 'fit, extrapolated'}) -> {r['delta_per_round']:.2f} delta/round")
        c = r["conditions"].get("p95_within_half_epoch")
        if c is None:
            print("  p95 condition not evaluated by the harness (run without --epoch-seconds)")
        else:
            e = a.epoch_seconds
            lim = f" vs epoch/2 {e / 2:.0f}" if e else ""
            print(f"  p95 {r['p95']:.0f}{lim}: {'PASS' if c else 'FAIL'}; conditions {r['conditions']}")
    if not pooled:
        return
    lo, hi = pooled["p_ci"]
    print(f"\npooled acceptance {k}/{n} = {pooled['p']:.3f} [{lo:.3f}, {hi:.3f}] "
          f"(paper AccMeas {float(pooled['paper_AccMeas']):.3f})")


if __name__ == "__main__":
    main()
