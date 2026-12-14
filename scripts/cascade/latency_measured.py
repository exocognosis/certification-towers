#!/usr/bin/env python3
"""Vote-step latency at N = 10,000 from measured Lemur+ costs.

Per-signer costs come from Lemur+'s own benchmark (src/bin/bench_aggregate.rs,
profile D256_K4: tau=20, omega=2, kappa=5, kappa'=4, n=4), run on this Mac
(Apple Silicon, 8 threads, portable code path; Lemur+'s published numbers use
x86 AVX-512) at N = 1,024: see bench_aggregate_mac.txt.

Scaling to the multi-hop shapes: the opening merge (76.5% of aggregation)
and the HVC part of verification are scaled by the number of opening ring
elements, 2*tau*omega*kappa + k*n*kappa'. Message sizes come from
lemur_multihop_params.json. Root proof time is Lemur+'s published LaBRADOR
proof layer (about 0.10 s), not measured here.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
N_BENCH = 1024
PRE_VERIFY_MS = 361.02 / N_BENCH                     # individual signature check, per signer
HVC_MERGE_MS = 1060.0 / N_BENCH                      # opening merge, per child (profile shape)
OTHER_MERGE_MS = (7.09 + 3.91 + 7.35) / N_BENCH      # KOTS sum + weights + pk serialization
VERIFY_LINEAR_MS = (7.35 + 4.12 + 1.98) / N_BENCH    # per covered signer
VERIFY_CONST_HVC_MS, VERIFY_CONST_KOTS_MS = 1.38, 0.139
PROFILE_COORDS = 2 * 20 * 2 * 5 + 4 * 4 * 4          # 464
T_PROOF_S = 0.10
DELAY_S = 0.05


def coords(row):
    return 2 * 12 * row["hvc_omega"] * row["hvc_kappa"] + 4 * row["kots_n"] * row["hvc_kappa_prime"]


def step_latency(row, link_bps, verify_children):
    fan = [int(x) for x in str(row["fanins"]).strip("()[] ").split(",") if x.strip()]
    msg_bits = row["message_bits_by_level"]
    scale = coords(row) / PROFILE_COORDS
    merge_ms = HVC_MERGE_MS * scale + OTHER_MERGE_MS
    total, covered, parts = T_PROOF_S, 1, []
    for lvl, m in enumerate(fan, start=1):
        compute = m * merge_ms
        if lvl == 1:
            compute += m * PRE_VERIFY_MS
        elif verify_children:
            per_child = covered * VERIFY_LINEAR_MS + VERIFY_CONST_HVC_MS * scale + VERIFY_CONST_KOTS_MS
            compute += m * per_child
        transfer = m * msg_bits[lvl - 1] / link_bps
        t = compute / 1000 + transfer + DELAY_S
        parts.append((lvl, m, compute / 1000, transfer))
        total += t
        covered *= m
    return total, parts


def main():
    rows = [r for r in json.load(open(os.path.join(HERE, "lemur_multihop_params.json")))
            if r["N"] == 10_000 and r["feasible"]]
    print("Vote-step latency, N = 10,000 (seconds); 50 ms one-way delay per level, root proof 0.10 s")
    print(f"{'tree':<26}{'merge/child':>12}{'1 Gbit/s':>10}{'+verify':>9}{'100 Mbit/s':>12}{'+verify':>9}")
    for r in rows:
        scale = coords(r) / PROFILE_COORDS
        merge = HVC_MERGE_MS * scale + OTHER_MERGE_MS
        name = f"{r['mode']} {r['fanins']}"
        vals = [step_latency(r, bps, v)[0] for bps in (1e9, 1e8) for v in (False, True)]
        print(f"{name:<26}{merge:>10.2f}ms{vals[0]:>10.2f}{vals[1]:>9.2f}{vals[2]:>12.2f}{vals[3]:>9.2f}")
        _, parts = step_latency(r, 1e9, True)
        for lvl, m, comp, tr in parts:
            print(f"    level {lvl}: fan-in {m:>5}, compute {comp:6.3f} s (incl. checks), transfer {tr:6.3f} s at 1 Gbit/s")
    print("\n'+verify' adds a full check of every child aggregate at levels >= 2 (defence against")
    print("malicious intermediate aggregators); level 1 always checks each individual signature.")


if __name__ == "__main__":
    main()
