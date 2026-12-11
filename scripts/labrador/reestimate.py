#!/usr/bin/env python3
"""LaBRADOR feasibility at the multi-hop (cascade-domination) norm limits.

For every feasible row of the multi-hop parameter port
(contraction-hypothesis/lemur_multihop_*.json) and for Lemur+'s four published
one-hop rows, this recomputes the Chihuahua global-norm statement exactly as
Lemur+'s params/lemur_plus_params.sage does (get_chihuahua_global_config):

  coordinates = 2*tau*omega*kappa + k*n*kappa'
  base_rank   = 4 * limbs * coordinates
  normsq      = d * coordinates * sum_i (w_i * D_i)^2
  cap         = largest normsq accepted by Lemur+'s mirror of LaBRADOR init_proof()

and runs that mirror (labrador/lemur_plus/analyze_params.py:init_proof_search)
at normsq. A row has a valid LaBRADOR parameter set iff init_proof_search
returns parameters, normsq <= cap and every weighted digit fits int16.

It also writes candidates.tsv for run_bench.sh (same format as
contraction-hypothesis/labrador-kit).

Usage:
  python3 -I reestimate.py --lemur-plus DIR --out-dir OUT PORT_JSON[:TAG] ...
"""
import argparse
import importlib.util
import json
import math
import os
import sys

D, K, TAU, Q = 256, 4, 12, 2 ** 32 - 99
INT16_MAX = 32767

# Lemur+ params/summary.txt, tau = 12, commit 8b9b1be:
# N, n, omega, kappa, radix, bounds, weights, published proof KiB,
# published global_normsq, published global_normsq_cap, published base rank.
PUBLISHED = [
    (1024, 4, 5, 3, 132, (66, 66, 48), (1, 11, 148), 44.17, 5326665007104, 7009386627071, 4896),
    (32768, 5, 4, 5, 714, (357, 347), (1, 19), 44.03, 6473000151040, 6642882751146, 4640),
    (131072, 5, 5, 4, 152, (76, 76, 65), (1, 8, 107), 44.67, None, None, None),
    (1048576, 6, 5, 5, 154, (77, 77, 59), (1, 7, 100), 45.20, None, None, None),
]


def load_init_proof(lemur_dir):
    path = os.path.join(lemur_dir, "labrador", "lemur_plus", "analyze_params.py")
    spec = importlib.util.spec_from_file_location("analyze_params", path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["analyze_params"] = mod
    spec.loader.exec_module(mod)
    return mod.init_proof_search


def max_normsq(init_proof, base_rank):
    # Same search as lemur_plus_params.sage:labrador_max_normsq.
    lo, hi = 0, min((Q // 125) ** 2, 2 ** 56)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if init_proof(base_rank, mid) is not None:
            lo = mid
        else:
            hi = mid - 1
    return lo


def check(init_proof, label, expected, tau, N, n, omega, kappa, radix, bounds, weights, cap_cache):
    limbs = len(bounds)
    coords = 2 * tau * omega * kappa + K * n * kappa
    base_rank = 4 * limbs * coords
    e_d = sum((w * b) ** 2 for w, b in zip(weights, bounds))
    e_r = sum((radix ** i / w) ** 2 for i, w in enumerate(weights))
    normsq = D * coords * e_d
    if base_rank not in cap_cache:
        cap_cache[base_rank] = max_normsq(init_proof, base_rank)
    cap = cap_cache[base_rank]
    ip = init_proof(base_rank, normsq)
    int16_ok = all(w * b <= INT16_MAX for w, b in zip(weights, bounds))
    feasible = ip is not None and normsq <= cap and int16_ok
    args = (f"--candidate {tau} {N} {n} {omega} {kappa} {radix} {limbs} "
            f"{':'.join(map(str, bounds))} {':'.join(map(str, weights))}")
    return {
        "label": label, "expected_KiB": expected, "N": N, "n": n, "omega": omega,
        "kappa": kappa, "radix": radix, "limbs": limbs, "bounds": list(bounds),
        "weights": list(weights), "coordinates": coords, "base_rank": base_rank,
        "global_normsq": normsq, "global_normsq_cap": cap,
        "normsq_over_cap": normsq / cap if cap else None,
        "log2_global_l2": 0.5 * math.log2(normsq),
        "extracted_entity_l2": math.ceil(2 * math.sqrt(normsq * e_r)),
        "int16_ok": int16_ok, "init_proof": ip, "labrador_feasible": feasible,
        "bench_args": args,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lemur-plus", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("ports", nargs="+", help="port JSON, optionally suffixed :TAG")
    a = ap.parse_args()
    init_proof = load_init_proof(a.lemur_plus)
    os.makedirs(a.out_dir, exist_ok=True)
    cache, rows = {}, []
    for N, n, om, ka, rx, b, w, kib, pub_nsq, pub_cap, pub_rank in PUBLISHED:
        r = check(init_proof, f"published-N{N}", kib, TAU, N, n, om, ka, rx, b, w, cache)
        if pub_nsq is not None:
            r["matches_published_summary"] = (
                r["global_normsq"] == pub_nsq and r["global_normsq_cap"] == pub_cap
                and r["base_rank"] == pub_rank)
        rows.append(r)
    for spec in a.ports:
        path, _, tag = spec.partition(":")
        for p in json.load(open(path)):
            if not p.get("feasible") or "hvc_digit_bounds" not in p:
                continue
            assert p["hvc_kappa"] == p["hvc_kappa_prime"]
            fan = "x".join(str(f) for f in p["fanins"])
            label = f"{tag + '-' if tag else ''}depth{len(p['fanins'])}-{fan}"
            r = check(init_proof, label, "-", TAU, p["N"], p["kots_n"], p["hvc_omega"],
                      p["hvc_kappa"], p["hvc_radix"], tuple(p["hvc_digit_bounds"]),
                      tuple(p["hvc_limb_weights"]), cache)
            r["port_beta_agg"] = p["hvc_beta_agg"]
            r["port_log2_beta_sigma"] = math.log2(p["kots_beta_sigma"])
            r["port_beta_hvc_l2"] = p["hvc_beta_hvc_l2"]
            # The port's HVC MSIS-2 bound must equal 2 * extracted entity bound.
            r["port_extraction_consistent"] = p["hvc_beta_hvc_l2"] == 2 * r["extracted_entity_l2"]
            rows.append(r)
    with open(os.path.join(a.out_dir, "feasibility.json"), "w") as fh:
        json.dump(rows, fh, indent=1)
    with open(os.path.join(a.out_dir, "candidates.tsv"), "w") as fh:
        for r in rows:
            if r["labrador_feasible"]:
                fh.write(f"{r['label']}\t{r['expected_KiB']}\t{r['bench_args']}\n")
    hdr = ("label", "base_rank", "normsq", "cap", "normsq/cap", "join", "f", "b", "kappa", "kappa1", "feasible")
    print("\t".join(hdr))
    for r in rows:
        ip = r["init_proof"] or {}
        print("\t".join(str(x) for x in (
            r["label"], r["base_rank"], r["global_normsq"], r["global_normsq_cap"],
            f"{r['normsq_over_cap']:.4f}", ip.get("join"), ip.get("f"), ip.get("b"),
            ip.get("kappa"), ip.get("kappa1"), r["labrador_feasible"])))
    for r in rows:
        if "matches_published_summary" in r and not r["matches_published_summary"]:
            print(f"WARNING: {r['label']} does not reproduce Lemur+ summary.txt")
        if "port_extraction_consistent" in r and not r["port_extraction_consistent"]:
            print(f"WARNING: {r['label']} port beta_HVC_l2 != 2*extracted entity bound")


if __name__ == "__main__":
    main()
