#!/usr/bin/env python3
"""On-chain certificate latency under window scheduling, and the one-hour counterfactual.

Model (status: derived). After boundary h, members start batch k (k = 1, 2, ...) at the start of
signing window k, which opens 2 blocks after h and lasts W blocks. Each window independently yields
an accepted certificate with probability q (it may instead reject, abort, or lose a member). The
certificate is ready when the first successful batch ends, so
    latency = 2 blocks + (K - 1) * W blocks + batch,   K ~ Geometric(q).
Quantiles of K are exact: P(K <= k) = 1 - (1 - q)^k.

Inputs, all measured in gate4 (four members, 60 seats, two member hosts, epochs of 8,200 blocks):
  block time 1.2495 s; window W = 700 blocks; one S = 4 batch = 569 blocks (711 s);
  51 windows: 21 accepted, 9 rejected in phase b, 21 aborted in phase a, 15 of them with a member absent;
  measured latency p50 1,591 s, p95 4,263 s, max 5,074 s over 21 certificates.

Run:  python3 -I cadence_model.py
"""
BLOCK_S = 1.2495
WINDOW_BLOCKS = 700
BATCH_S = 569 * BLOCK_S
LEAD_S = 2 * BLOCK_S
WINDOWS, ACCEPTED, REJECTED, ABORTED, ABSENT = 51, 21, 9, 21, 15
BOUNDARIES = 22               # the 15 absences all fell in a boundary's first window (DIAGNOSIS.md)
MEASURED = {"p50": 1591, "p95": 4263, "max": 5074}
POOLED = (93, 159)            # batches reaching phase b that succeeded, all networked runs


def wilson(k, n, z=1.96):
    p, d = k / n, 1 + z * z / n
    c, r = p + z * z / (2 * n), z * (p * (1 - p) / n + z * z / (4 * n * n)) ** 0.5
    return (c - r) / d, (c + r) / d


def k_at(q, level):
    """Smallest k with P(K <= k) >= level."""
    k = 1
    while 1 - (1 - q) ** k < level:
        k += 1
    return k


def latency(k, window_s):
    return LEAD_S + (k - 1) * window_s + BATCH_S


def row(name, q, window_blocks):
    w = window_blocks * BLOCK_S
    k50, k95 = k_at(q, 0.5), k_at(q, 0.95)
    p_hour = 1 - (1 - q) ** max(0, int((3600 - LEAD_S - BATCH_S) // w) + 1)
    print(f"  {name:<52} q={q:.3f} W={window_blocks:4d}  p50 {latency(k50, w):6.0f}s (k={k50})"
          f"  p95 {latency(k95, w):6.0f}s (k={k95})  P(<=3600s) {p_hour:.3f}")


def structured(p_first_lost, q, window_blocks, level):
    """First window lost with probability p_first_lost (a member absent), every window with all
    members present succeeding with probability q. Returns the latency at the given quantile."""
    w = window_blocks * BLOCK_S
    k, cdf = 0, 0.0
    while cdf < level:
        k += 1
        if k == 1:
            pk = (1 - p_first_lost) * q
        else:
            stay = p_first_lost + (1 - p_first_lost) * (1 - q)
            pk = stay * (1 - q) ** (k - 2) * q
        cdf += pk
    return latency(k, w), k


def main():
    print("== check: gate4 as run ==")
    q_present = ACCEPTED / (WINDOWS - ABSENT)
    p_first = ABSENT / BOUNDARIES
    m50, k50 = structured(p_first, q_present, WINDOW_BLOCKS, 0.5)
    m95, k95 = structured(p_first, q_present, WINDOW_BLOCKS, 0.95)
    print(f"  structured (first window lost w.p. {ABSENT}/{BOUNDARIES}, then q={ACCEPTED}/{WINDOWS - ABSENT}):"
          f" p50 {m50:.0f}s (k={k50}), p95 {m95:.0f}s (k={k95})")
    q_run = ACCEPTED / WINDOWS
    row("independent windows (all 51, q=21/51)", q_run, WINDOW_BLOCKS)
    print(f"  measured: p50 {MEASURED['p50']}s, p95 {MEASURED['p95']}s, max {MEASURED['max']}s (21 certificates)")
    print("  note: model and check use the same run")
    print("\n== counterfactual: no window lost to an absent member (status: derived) ==")
    row("q = 21/36 (all members present; includes 6 phase-a aborts)", q_present, WINDOW_BLOCKS)
    lo, hi = wilson(ACCEPTED, WINDOWS - ABSENT)
    row("q at the Wilson 95% lower bound of 21/36", lo, WINDOW_BLOCKS)
    row("q at the Wilson 95% upper bound of 21/36", hi, WINDOW_BLOCKS)
    print("  covers one checkpoint signature under a fixed key, windows of 875 s")


if __name__ == "__main__":
    main()
