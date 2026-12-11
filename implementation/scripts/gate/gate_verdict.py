#!/usr/bin/env python3
"""Step 5 48 h gate verdict from the devnet's own status log (devnet-status.jsonl).

Clock: the validators host's status rows (one every ~30 s), never member metrics: members write
their checkpoint row a block before the certificate lands, so their certified_height can read one
epoch stale. Latency of boundary h = first row with tower.certified_height >= h minus first row
with chain height >= h (resolution = the row interval).

Gate: >= --need consecutive certified boundaries, p95 latency <= --p95-max s, no skipped boundary
inside the run; block time reported overall and per epoch.

  gate_verdict.py devnet-status.jsonl [--epoch 5500] [--need 24] [--p95-max 3600] [--json]
"""
import argparse
import json
import math
import sys


def load(path):
    rows = []
    for line in open(path):
        line = line.strip()
        if line.startswith("{"):
            r = json.loads(line)
            if r.get("heights"):
                rows.append(r)
    return rows


def verdict(rows, E, need, p95_max):
    reach, cert = {}, {}
    for r in rows:
        t, h = r["time"], max(r["heights"].values())
        for k in range(1, h // E + 1):
            reach.setdefault(k * E, (t, h))
        ch = (r.get("tower") or {}).get("certified_height") or 0
        for k in range(1, ch // E + 1):
            cert.setdefault(k * E, (t, h))
    last_h = max(max(r["heights"].values()) for r in rows)
    boundaries = sorted(reach)
    per = []
    for b in boundaries:
        if b in cert:
            per.append({"boundary": b, "latency_s": round(cert[b][0] - reach[b][0]), "blocks": cert[b][1] - b})
        elif last_h >= b + E:
            per.append({"boundary": b, "skipped": True})
        else:
            per.append({"boundary": b, "pending": True})
    run, best = 0, 0
    for p in per:
        if "latency_s" in p:
            run += 1
            best = max(best, run)
        elif p.get("skipped"):
            run = 0
    lats = sorted(p["latency_s"] for p in per if "latency_s" in p)
    p95 = lats[min(len(lats) - 1, math.ceil(0.95 * len(lats)) - 1)] if lats else None
    span_t, span_h = rows[-1]["time"] - rows[0]["time"], last_h - max(rows[0]["heights"].values())
    epoch_bt = []
    for b in boundaries:
        if b + E in reach:
            epoch_bt.append({"epoch_from": b, "block_s": round((reach[b + E][0] - reach[b][0]) / E, 4)})
    skipped = [p["boundary"] for p in per if p.get("skipped")]
    return {
        "certified": len(lats), "max_consecutive": best, "skipped": skipped,
        "p95_s": p95, "max_s": lats[-1] if lats else None, "median_s": lats[len(lats) // 2] if lats else None,
        "block_s_overall": round(span_t / span_h, 4) if span_h else None, "block_s_per_epoch": epoch_bt,
        "per_boundary": per, "hours": round(span_t / 3600, 2),
        "pass": bool(lats) and best >= need and not skipped and p95 <= p95_max,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("status")
    ap.add_argument("--epoch", type=int, default=5500)
    ap.add_argument("--need", type=int, default=24)
    ap.add_argument("--p95-max", type=float, default=3600)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    v = verdict(load(a.status), a.epoch, a.need, a.p95_max)
    if a.json:
        print(json.dumps(v, indent=1))
        return
    for p in v["per_boundary"]:
        print(p)
    print({k: v[k] for k in ("hours", "certified", "max_consecutive", "skipped", "median_s", "p95_s", "max_s",
                             "block_s_overall", "pass")})
    sys.exit(0 if v["pass"] else 1)


if __name__ == "__main__":
    main()
