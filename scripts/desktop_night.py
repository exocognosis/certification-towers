#!/usr/bin/env python3
"""Transformations of the 2026-10-20 desktop night run (committee signing, one host).

Source: the desktop committee run of 2026-10-20 (Sec. speed), coordinator binding
on, MP-SPDZ 6a2256e. Pass the run's extracted `desktop-results` folder as the
argument.

Run:  python3 -I desktop_night.py <desktop-results dir>

Prints:
 1. medians and spreads per (n, protocol), and the change from the rev-4 table;
 2. per-phase rounds and linear fits in n (key, a, b);
 3. random mode against audit mode, and attempts against the model;
 4. per-round cost against injected one-way delay (from round_cost.jsonl);
 5. latency lower bounds per signature with measured slopes, n = 63..255 and the
    n = 1,447 extrapolation;
 6. single-host scaling exponents, memory, and failures.
"""
import glob
import json
import os
import statistics as st
import sys
from math import comb, log

REV4 = {  # the same implementation without the coordinator binding, same host
    ("SH", 63): (2508, 69.68, 40.2), ("MA", 63): (2802, 72.27, 61.4),
    ("SH", 95): (2604, 70.32, 90.3), ("MA", 95): (2962, 73.55, 160.1),
    ("SH", 127): (2700, 70.78, 156.5), ("MA", 127): (3122, 74.83, 353.5),
    ("SH", 191): (2892, 71.51, 395.5), ("MA", 191): (3442, 77.76, 1564.7),
    ("SH", 255): (3082, 71.76, 778.7), ("MA", 255): (3760, 81.01, 5278.0),
}
P_ACC = 66 / 390       # committee acceptance over 390 logged attempts (paper_numbers.MEASURED)
PROT = {"atlas-party.x": "SH", "malicious-atlas-party.x": "MA"}


def linfit(xs, ys):
    mx, my = st.mean(xs), st.mean(ys)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    a = my - b * mx
    res = max(abs(y - (a + b * x)) for x, y in zip(xs, ys))
    return a, b, res


def load(d):
    runs = []
    for f in sorted(glob.glob(os.path.join(d, "runs", "n*.json"))):
        r = json.load(open(f))
        r["_file"] = os.path.basename(f)
        runs.append(r)
    results = [json.loads(l) for l in open(os.path.join(d, "results.jsonl"))]
    rc = [json.loads(l) for l in open(os.path.join(d, "round_cost.jsonl"))]
    return runs, results, rc


def main(d):
    runs, results, rc = load(d)
    ok = [r for r in results if r.get("status") == "ok" and not r.get("preflight")]
    groups = {}
    for r in ok:
        groups.setdefault((PROT[r["protocol"]], r["n"], r["mode"]), []).append(r)

    print("== 1. medians, spread over repeats, and change from the no-binding runs ==")
    for (p, n, mode), rs in sorted(groups.items(), key=lambda k: (k[0][2], k[0][1], k[0][0])):
        w = [r["wall_per_attempt_s"] for r in rs]
        R = sorted({r["rounds_per_attempt"] for r in rs})
        M = sorted({round(r["mb_per_party_per_attempt"], 2) for r in rs})
        line = (f"  {p} n={n:3d} {mode:6s} runs={len(rs)} wall/attempt median {st.median(w):7.1f}s "
                f"range {min(w):.1f}-{max(w):.1f} ({100 * (max(w) - min(w)) / st.median(w):4.1f}% of median) "
                f"rounds {R} MB {M}")
        if mode == "audit":
            r4 = REV4[(p, n)]
            Rm = st.median(r["rounds_per_attempt"] for r in rs)
            Mm = st.median(r["mb_per_party_per_attempt"] for r in rs)
            line += (f" | vs no binding: rounds {Rm - r4[0]:+.0f}, MB {Mm - r4[1]:+.2f}, "
                     f"wall {100 * (st.median(w) / r4[2] - 1):+.1f}%")
        print(line)

    print("\n== 2. per-phase rounds (audit, accepted attempt) and fits in n ==")
    phase = {}
    for r in runs:
        if "audit" not in r["_file"] or "preflight" in r["_file"]:
            continue
        p = PROT[r["protocol"]]
        for m in r["measurements"]:
            phase.setdefault((p, m["phase"]), {}).setdefault(r["parties"], set()).add((m["rounds"], round(m["per_party_mb"], 2)))
    fits = {}
    for (p, ph), byn in sorted(phase.items()):
        ns = sorted(byn)
        rounds = [min(v[0] for v in byn[n]) for n in ns]
        mbs = [min(v[1] for v in byn[n]) for n in ns]
        a, b, res = linfit(ns, rounds)
        am, bm, resm = linfit(ns, mbs)
        fits[(p, ph)] = (a, b, am, bm)
        print(f"  {p} phase {ph:3s}: rounds {dict(zip(ns, rounds))} -> {a:.1f} + {b:.3f} n (max residual {res:.1f});"
              f" MB {a and ''}{am:.2f} + {bm:.4f} n (max residual {resm:.2f})")
    for p in ("SH", "MA"):
        for n in (1447, 1701):
            R = sum(fits[(p, ph)][0] + fits[(p, ph)][1] * n for ph in ("a", "b"))
            M = sum(fits[(p, ph)][2] + fits[(p, ph)][3] * n for ph in ("a", "b"))
            print(f"  extrapolation {p} n={n}: about {R:.0f} rounds and {M:.1f} MB per party per attempt "
                  f"({n / 255:.1f}x beyond the largest measured n)")

    print("\n== 3. random mode (real rejection) against audit mode, n = 63 ==")
    for p in ("SH", "MA"):
        aud = [r["wall_per_attempt_s"] for r in groups[(p, 63, "audit")]]
        rnd = [r["wall_per_attempt_s"] for r in groups[(p, 63, "random")]]
        print(f"  {p}: random/audit wall per attempt = {st.median(rnd) / st.median(aud):.3f} (medians)")
    rnd_files = [r for r in runs if "random" in r["_file"]]
    att = [len(r["attempts"]) for r in rnd_files]
    acc_b = {PROT[r["protocol"]]: sorted({m["rounds"] for m in r["measurements"] if m["phase"] == "b"}) for r in rnd_files}
    print(f"  attempts per signature: {att}; total {sum(att)} for {len(att)} signatures; "
          f"expected {len(att) / P_ACC:.1f} at p = {P_ACC}")
    # Pr[at least len(att) acceptances in sum(att) Bernoulli(p) trials] = Pr[total attempts <= observed]
    T, k = sum(att), len(att)
    tail = sum(comb(T, j) * P_ACC ** j * (1 - P_ACC) ** (T - j) for j in range(k, T + 1))
    print(f"  Pr[{k} signatures need <= {T} attempts | p = {P_ACC}] = {tail:.3f}")
    print(f"  phase-b rounds seen in random mode (rejected vs accepted attempts): {acc_b}")

    print("\n== 4. per-round cost against injected one-way delay ==")
    slopes = {}
    cells = {}
    for r in rc:
        cells.setdefault((r["protocol"], r["parties"], r["delay_ms"], r["length"]), []).append(r)
    for prot in ("atlas-party.x", "malicious-atlas-party.x"):
        for npar in (3, 15):
            xs, ys = [], []
            for dly in sorted({k[2] for k in cells if k[0] == prot and k[1] == npar}):
                lo = cells[(prot, npar, dly, 20)]
                hi = cells[(prot, npar, dly, 120)]
                dw = st.median(h["wall_s"] for h in hi) - st.median(l["wall_s"] for l in lo)
                dr = st.median(h["rounds"] for h in hi) - st.median(l["rounds"] for l in lo)
                xs.append(dly)
                ys.append(1000 * dw / dr)
            a, b, res = linfit(xs, ys)
            slopes[(PROT[prot], npar)] = (a, b)
            print(f"  {PROT[prot]} n={npar:2d}: ms per round {dict(zip(xs, [round(y, 2) for y in ys]))}"
                  f" -> {a:+.2f} ms + {b:.3f} x delay (max residual {res:.2f} ms)")

    print("\n== 5. latency lower bound per signature, MA, measured rounds and slope ==")
    bmin = min(v[1] for k, v in slopes.items() if k[0] == "MA")
    bmax = max(v[1] for k, v in slopes.items() if k[0] == "MA")
    rounds_ma = {n: st.median(r["rounds_per_attempt"] for r in groups[("MA", n, "audit")]) for n in (63, 95, 127, 191, 255)}
    R1447 = sum(fits[("MA", ph)][0] + fits[("MA", ph)][1] * 1447 for ph in ("a", "b"))
    rounds_ma[1447] = R1447
    for n, R in rounds_ma.items():
        for S in (1, 8):
            it = 1 / (1 - (1 - P_ACC) ** S)
            row = []
            for dly in (10, 50):
                row.append(f"delta={dly}ms: {it * R * dly / 1000:6.0f}s at slope 1, "
                           f"{it * R * dly * bmin / 1000:5.0f}-{it * R * dly * bmax / 1000:5.0f}s at measured slopes")
            print(f"  n={n:5d} S={S} rounds {R:.0f} iterations {it:.2f}: " + "; ".join(row))

    print("\n== 6. single-host scaling, memory, failures ==")
    for p in ("SH", "MA"):
        ns = [n for n in (63, 95, 127, 191, 255) if (p, n, "audit") in groups]
        w = [st.median(r["wall_per_attempt_s"] for r in groups[(p, n, "audit")]) for n in ns]
        a, b, res = linfit([log(n) for n in ns], [log(x) for x in w])
        rss = [st.median(r["peak_rss_party_mb"] for r in groups[(p, n, "audit")]) for n in ns]
        print(f"  {p}: wall/attempt ~ n^{b:.2f} on one 64-thread host; peak RSS per party {dict(zip(ns, rss))} MB")
    tries = {}
    for r in results:
        if r.get("preflight"):
            continue
        k = (PROT[r["protocol"]], r["n"], r["mode"])
        tries.setdefault(k, [0, 0])
        tries[k][0] += 1
        tries[k][1] += r.get("status") == "ok"
    for k, (t, s) in sorted(tries.items()):
        if t != s:
            print(f"  {k}: {s} of {t} tries succeeded")
    print(f"  every successful run verified: {all(r.get('signature_verified') for r in ok)}; "
          f"audit runs byte-identical: {all(r.get('byte_identical') for r in ok if r['mode'] == 'audit')}")


if __name__ == "__main__":
    main(sys.argv[1])
