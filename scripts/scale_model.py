#!/usr/bin/env python3
"""Networked scaling model for committee signing (malicious-with-abort, S = 4 per batch).

Run:  python3 -I scale_model.py <desktop-results dir> <gate-fleet dir> [figure.pdf]

Inputs (archived, nothing re-run):
  desktop-results  the 2026-10-20 desktop night (one 64-thread host, S = 1, n = 63..255):
                   rounds and peak RSS per party, used only for quantities whose fits are near exact.
  gate-fleet       gate24 (15 seats) and gate63 / step6 (63 seats): two member hosts 49.7 ms apart
                   one way, S = 4, with per-phase rounds, MB per party and CPU seconds per party.

Model, per phase p in {a, b} of one S = 4 batch:
    wall_p(n) = c_p * rounds_p(n) * delta  +  kappa_p * cpu_p(n) * P_host / C_host
  delta = one-way delay, P_host = parties on the busiest host, C_host = its hardware threads,
  cpu_p(n) = CPU seconds per party. c_p and kappa_p are solved from gate24 and gate63 (two
  equations, two unknowns: a calibration, not a fit). Checks: c_p against the loopback per-round
  slopes measured independently (netem probe at 50 ms: 1.01-1.19), and the whole model
  against gate4, a different layout (4 members, 60 parties, 30 per host) that was not used.

The single-host wall time is NOT used for scaling: its local slope rises from about 2.2 to 4.2
between n = 63 and 255 (thread contention: 4n-1 threads per party on 64 hardware threads), so
it is not a power law. CPU per party at large n is bracketed instead (section 4).
Prints: 1. inputs; 2. calibration; 3. out-of-sample check; 4. projections; 5. hardware.
"""
import glob
import json
import os
import statistics as st
import sys
import tarfile

DELTA = 0.0497                      # one-way fsn1 <-> ash, s (paper, networked runs)
LOOPBACK_SLOPES = (1.01, 1.19)      # per-round cost in units of delay, netem probe at 50 ms (paper RoundCostLo/Hi)
POOLED_BATCHES = (93, 159)  # rounds reaching phase b that succeeded, S = 4, all networked runs incl. gate4 (round_audit rates)
GATE4_ROUND_S = 569 * 1.2495        # one S = 4 attempt in gate4: 569 blocks at 1.2495 s/block
                                    # (gate4/final-2026-11-21/DIAGNOSIS.md, from metrics-member-0)
GATE4_LAYOUT = dict(n=60, parties_per_host=30, threads=8)
S4_EXTRA_ROUNDS = None              # phase-a rounds S = 4 adds over S = 1, measured below


def linfit(xs, ys):
    mx, my = st.mean(xs), st.mean(ys)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return my - b * mx, b, max(abs(y - (my - b * mx + b * x)) for x, y in zip(xs, ys))


def single_host(d):
    """Median rounds (phase a) and peak RSS per party (MB, max over phases) per n, MA audit."""
    rows = {}
    for f in sorted(glob.glob(os.path.join(d, "runs", "n*.json"))):
        r = json.load(open(f))
        if r.get("mode") != "audit" or "malicious" not in r["protocol"]:
            continue
        for m in r["measurements"]:
            if m["phase"] in ("a", "b"):
                rows.setdefault((r["parties"], m["phase"]), []).append(m)
    ns = sorted({n for n, _ in rows})
    rounds_a = {n: st.median(m["rounds"] for m in rows[(n, "a")]) for n in ns}
    rss = {n: max(st.median(m["max_rss_mb"] for m in rows[(n, p)]) for p in "ab") for n in ns}
    return ns, rounds_a, rss


def gate_rows(gdir, g):
    def walk(o, acc):
        if isinstance(o, dict):
            if "wall_s" in o and "cpu_s_party_mean" in o:
                acc.append(o)
            for v in o.values():
                walk(v, acc)
        elif isinstance(o, list):
            for v in o:
                walk(v, acc)
    plain = os.path.join(gdir, g, "out", "h0", "root", "gate-run", "report.json")
    if os.path.exists(plain):
        rep = json.load(open(plain))
    else:
        with tarfile.open(os.path.join(gdir, g, "out", "host0.tgz")) as tf:
            rep = json.load(tf.extractfile("root/gate-run/report.json"))
    fleet = json.load(open(os.path.join(gdir, g, "fleet.json")))
    cfg = fleet["config"]
    per_host = {}
    for p, h in zip(cfg["powers"], cfg["place"]):
        per_host[h] = per_host.get(h, 0) + p
    acc = []
    walk(rep, acc)
    out = {"n": sum(cfg["powers"]), "per_host": per_host, "S": cfg.get("parallel")}
    for ph in "ab":
        v = [r for r in acc if r["phase"] == ph]
        out[ph] = {k: st.median(r[k] for r in v)
                   for k in ("wall_s", "rounds", "per_party_mb", "cpu_s_party_mean", "max_rss_mb")}
        out[ph]["count"] = len(v)
        out[ph]["rows"] = v
    return out


def solve2(a1, b1, y1, a2, b2, y2):
    det = a1 * b2 - a2 * b1
    return (y1 * b2 - y2 * b1) / det, (a1 * y2 - a2 * y1) / det


def main():
    d, gdir = sys.argv[1], sys.argv[2]
    fig = sys.argv[3] if len(sys.argv) > 3 else None
    ns, rounds_a1, rss1 = single_host(d)
    ra0, ra1, ra_res = linfit(ns, [rounds_a1[n] for n in ns])
    rs0, rs1, rs_res = linfit(ns, [rss1[n] for n in ns])
    g15, g63 = gate_rows(gdir, "gate24"), gate_rows(gdir, "gate63")
    g63b = gate_rows(gdir, "step6")
    s4_extra = st.mean([g["a"]["rounds"] - (ra0 + ra1 * g["n"]) for g in (g15, g63)])
    rb4 = st.mean([g15["b"]["rounds"], g63["b"]["rounds"]])

    print("== 1. inputs ==")
    print(f"  one host, S=1, MA: rounds_a = {ra0:.1f} + {ra1:.3f} n (max residual {ra_res:.1f});"
          f" peak RSS/party = {rs0:.1f} + {rs1:.3f} n MB (max residual {rs_res:.1f}); n = {ns}")
    for name, g in (("gate24", g15), ("gate63", g63), ("step6", g63b)):
        print(f"  {name}: n={g['n']} S={g['S']} parties/host={g['per_host']}")
        for ph in "ab":
            x = g[ph]
            print(f"     phase {ph}: {x['count']} rows, wall {x['wall_s']:.1f}s rounds {x['rounds']:.0f}"
                  f" MB/party {x['per_party_mb']:.1f} CPU/party {x['cpu_s_party_mean']:.1f}s"
                  f" RSS/party {x['max_rss_mb']:.0f}MB")
    print(f"  S=4 adds {s4_extra:.0f} phase-a rounds over the S=1 fit; phase b has {rb4:.0f} rounds at S=4")

    # CPU, MB and RSS per party at S = 4: affine through the two networked sizes (two points)
    cpu = {ph: solve_line(g15, g63, ph, "cpu_s_party_mean") for ph in "ab"}
    mb = {ph: solve_line(g15, g63, ph, "per_party_mb") for ph in "ab"}
    # RSS at S = 4: the five-point S = 1 slope (near exact) plus the S = 4 offset measured at
    # 63 seats. The two-point S = 4 slope (15 -> 63) is too short a baseline to extrapolate.
    rss4 = (rs0 + (g63["b"]["max_rss_mb"] - (rs0 + rs1 * 63)), rs1)

    print("\n== 2. calibration (gate24 and gate63; two equations, two unknowns per phase) ==")
    par = {}
    for ph in "ab":
        rows = []
        for g in (g15, g63):
            busy = max(g["per_host"].values())
            rows.append((g[ph]["rounds"] * DELTA, g[ph]["cpu_s_party_mean"] * busy / 8, g[ph]["wall_s"]))
        c, k = solve2(*rows[0], *rows[1])
        par[ph] = (c, k)
        print(f"  phase {ph}: c = {c:.2f} (loopback slopes {LOOPBACK_SLOPES[0]}-{LOOPBACK_SLOPES[1]}),"
              f" kappa = {k:.2f} (CPU-to-wall factor on 8 vCPU)")
        print(f"           CPU/party = {cpu[ph][0]:.1f} + {cpu[ph][1]:.3f} n s;"
              f" MB/party = {mb[ph][0]:.1f} + {mb[ph][1]:.3f} n")
    # Identifiability: c and kappa come from two equations, so they are sensitive to one input.
    sens = []
    for f in (0.95, 1.05):
        rows = []
        for g, scale in ((g15, f), (g63, 1.0)):
            busy = max(g["per_host"].values())
            rows.append((g["a"]["rounds"] * DELTA, g["a"]["cpu_s_party_mean"] * busy / 8, g["a"]["wall_s"] * scale))
        sens.append(solve2(*rows[0], *rows[1])[0])
    print(f"  sensitivity: gate24 phase-a wall x0.95 / x1.05 gives c_a = {sens[0]:.2f} / {sens[1]:.2f}")
    pred63b = sum(par[ph][0] * g63b[ph]["rounds"] * DELTA
                  + par[ph][1] * g63b[ph]["cpu_s_party_mean"] * max(g63b["per_host"].values()) / 8
                  for ph in "ab")
    print(f"  step6 (same layout as gate63, separate run): model {pred63b:.0f}s, measured"
          f" {g63b['a']['wall_s'] + g63b['b']['wall_s']:.0f}s per batch")

    def batch(n, per_host, threads, cpu_mode="affine", delta=DELTA):
        t = 0.0
        for ph in "ab":
            rounds = (ra0 + ra1 * n + s4_extra) if ph == "a" else rb4
            c0, c1 = cpu[ph]
            cp = {"affine": c0 + c1 * n,
                  "proportional": (c0 + c1 * 63) * n / 63}[cpu_mode]
            t += par[ph][0] * rounds * delta + par[ph][1] * cp * per_host / threads
        return t

    print("\n== 3. out-of-sample check: gate4 (4 members, 60 parties, 30 per host; not used above) ==")
    p4 = batch(GATE4_LAYOUT["n"], GATE4_LAYOUT["parties_per_host"], GATE4_LAYOUT["threads"])
    print(f"  model {p4:.0f}s per S=4 batch, measured {GATE4_ROUND_S:.0f}s ({100 * (p4 / GATE4_ROUND_S - 1):+.1f}%)")

    print("\n== 4. projections per S=4 batch (status: projected) ==")
    print("  CPU/party bracket: affine = the two-point networked line; proportional = CPU/party grows")
    print("  in proportion to n from the 63-seat value (steeper). Rounds and delay as calibrated.")
    print("  n     hosts x threads   parties/host   affine        proportional  latency part")
    proj = []
    for n, hosts, thr in ((63, 2, 8), (127, 2, 8), (255, 2, 8), (255, 8, 8), (255, 4, 32),
                          (1447, 46, 8), (1447, 46, 32), (1447, 91, 32)):
        ph_ = -(-n // hosts)
        lo, hi = batch(n, ph_, thr, "affine"), batch(n, ph_, thr, "proportional")
        lat = sum(par[ph][0] * ((ra0 + ra1 * n + s4_extra) if ph == "a" else rb4) * DELTA for ph in "ab")
        proj.append((n, hosts, thr, ph_, lo, hi, lat))
        print(f"  {n:5d} {hosts:4d} x {thr:2d}         {ph_:5d}          {lo / 60:7.1f} min   {hi / 60:7.1f} min"
              f"   {lat / 60:5.1f} min")
    band = bootstrap_band(g15, g63, ra0, ra1, proj)
    print("\n== 4b. prediction band per S=4 batch (status: projected) ==")
    print(f"  {BOOT} bootstrap resamples of the per-attempt rows of gate24 and gate63 (within run and phase),")
    print("  recalibrating c, kappa and CPU/party each time; 5th percentile of the affine bracket to 95th of")
    print(f"  the proportional one, then widened by the {OOS_ERR:.0%} out-of-sample error at 60 seats (gate4).")
    print("  Valid only where hosts are not oversubscribed; model-form error beyond 63 seats is not covered.")
    for (n, hosts, thr, ph_, lo, hi, lat), (blo, bhi) in zip(proj, band):
        print(f"  {n:5d} {hosts:4d} x {thr:2d}   {ph_:5d}   point {lo / 60:6.1f}--{hi / 60:6.1f} min"
              f"   band {blo / 60:6.1f}--{bhi / 60:6.1f} min")
    k, m = POOLED_BATCHES
    eb = m / k
    print(f"  Expected batches per certificate at the pooled batch success {k}/{m} = {k / m:.3f}: {eb:.2f}.")
    plo, phi = wilson(k, m)
    print(f"  Band per certificate: band per batch x expected batches over the Wilson 95% interval of the")
    print(f"  batch success [{plo:.3f}, {phi:.3f}], i.e. {1 / phi:.2f}--{1 / plo:.2f} batches:")
    for (n, hosts, thr, ph_, lo, hi, lat), (blo, bhi) in zip(proj, band):
        print(f"  {n:5d} {hosts:4d} x {thr:2d}   {ph_:5d}   {blo / phi / 60:6.0f}--{bhi / plo / 60:4.0f} min")
    print("  Minutes per certificate (expected batches x batch time):")
    for n, hosts, thr, ph_, lo, hi, lat in proj:
        print(f"  {n:5d} {hosts:4d} x {thr:2d}   {ph_:5d}   {eb * lo / 60:6.0f}--{eb * hi / 60:4.0f} min"
              f"   latency {eb * lat / 60:4.0f} min")

    print("\n== 5. hardware per host (status: projected from near-exact or two-point fits) ==")
    print("  n     threads/party  total threads   RSS/party S=1   RSS/party S=4   MB/party/batch S=4")
    for n in (63, 127, 255, 1447):
        r1, r4 = rs0 + rs1 * n, rss4[0] + rss4[1] * n
        m4 = sum(mb[ph][0] + mb[ph][1] * n for ph in "ab")
        print(f"  {n:5d} {4 * n - 1:8d}     {n * (4 * n - 1):12,d}   {r1:8.0f} MB     {r4:8.0f} MB     {m4:8.0f} MB")
    print("  Per host: multiply the per-party figures by parties/host. 127 seats on the current two hosts")
    print(f"  (64 on the busier one): S=1 about {64 * (rs0 + rs1 * 127) / 1024:.0f} GB,"
          f" S=4 about {64 * (rss4[0] + rss4[1] * 127) / 1024:.0f} GB.")

    if fig:
        plot(fig, g15, g63, p4, batch, proj)


def wilson(k, n, z=1.96):
    p, d = k / n, 1 + z * z / n
    c, r = p + z * z / (2 * n), z * (p * (1 - p) / n + z * z / (4 * n * n)) ** 0.5
    return (c - r) / d, (c + r) / d


BOOT = 2000
OOS_ERR = 0.05


def bootstrap_band(g15, g63, ra0, ra1, proj, seed=20261121):
    """Resample each run's per-attempt rows (within phase), recompute the medians, recalibrate and
    reproject. Returns (low, high) seconds per batch for each projection row."""
    import random
    rnd = random.Random(seed)

    def med(g, ph, key, idx):
        return st.median(g[ph]["rows"][i][key] for i in idx)

    out = [[] for _ in proj]
    for _ in range(BOOT):
        gs = []
        for g in (g15, g63):
            r = {"n": g["n"], "per_host": g["per_host"]}
            for ph in "ab":
                rows = g[ph]["rows"]
                idx = [rnd.randrange(len(rows)) for _ in rows]
                r[ph] = {k: med(g, ph, k, idx) for k in ("wall_s", "rounds", "cpu_s_party_mean")}
            gs.append(r)
        b15, b63 = gs
        extra = st.mean([g["a"]["rounds"] - (ra0 + ra1 * g["n"]) for g in gs])
        rb = st.mean([b15["b"]["rounds"], b63["b"]["rounds"]])
        par, cpu = {}, {}
        for ph in "ab":
            rows = [(g[ph]["rounds"] * DELTA, g[ph]["cpu_s_party_mean"] * max(g["per_host"].values()) / 8,
                     g[ph]["wall_s"]) for g in gs]
            par[ph] = solve2(*rows[0], *rows[1])
            cpu[ph] = solve_line(b15, b63, ph, "cpu_s_party_mean")
        for j, (n, hosts, thr, ph_, lo, hi, lat) in enumerate(proj):
            vals = []
            for mode in ("affine", "proportional"):
                t = 0.0
                for ph in "ab":
                    rounds = (ra0 + ra1 * n + extra) if ph == "a" else rb
                    c0, c1 = cpu[ph]
                    cp = c0 + c1 * n if mode == "affine" else (c0 + c1 * 63) * n / 63
                    t += par[ph][0] * rounds * DELTA + par[ph][1] * cp * ph_ / thr
                vals.append(t)
            out[j].append(vals)
    band = []
    for samples in out:
        lo = sorted(v[0] for v in samples)[int(0.05 * BOOT)]
        hi = sorted(v[1] for v in samples)[int(0.95 * BOOT) - 1]
        band.append((lo * (1 - OOS_ERR), hi * (1 + OOS_ERR)))
    return band


def solve_line(g1, g2, ph, key):
    x1, x2, y1, y2 = g1["n"], g2["n"], g1[ph][key], g2[ph][key]
    b = (y2 - y1) / (x2 - x1)
    return y1 - b * x1, b


def plot(path, g15, g63, p4, batch, proj):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(6.2, 3.8))
    ns = [15, 31, 63, 95, 127, 191, 255, 383, 511, 767, 1023, 1447]
    for mode, ls, lab in (("affine", "-", "model, CPU/party affine in n"),
                          ("proportional", "--", "model, CPU/party proportional to n")):
        ax.plot(ns, [batch(n, min(n, 32), 8, mode) / 60 for n in ns], ls, color="#1f5aa6",
                label=lab + " (32 parties per 8-thread host)")
    ax.plot(ns, [batch(n, 0, 1, "affine") / 60 for n in ns], ":", color="#888",
            label="latency term only (rounds x delay)")
    ax.scatter([g15["n"], g63["n"]], [(g15["a"]["wall_s"] + g15["b"]["wall_s"]) / 60,
                                      (g63["a"]["wall_s"] + g63["b"]["wall_s"]) / 60],
               color="black", zorder=3, label="measured, calibration (gate24, gate63)")
    ax.scatter([60], [GATE4_ROUND_S / 60], marker="x", color="#c0392b", zorder=3,
               label="measured, check (gate4)")
    ax.axvspan(63, 1447, color="#eee", zorder=0)
    ax.text(300, 3.0, "projected over a network", color="#666", fontsize=8)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("committee seats n")
    ax.set_ylabel("minutes per S=4 batch")
    ax.legend(fontsize=6.5, loc="upper left")
    ax.grid(True, which="both", alpha=0.25)
    fig.tight_layout()
    fig.savefig(path)
    print(f"\n  figure written to {path}")


if __name__ == "__main__":
    main()
