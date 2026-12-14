#!/usr/bin/env python3
"""Lemur+ parameter search with multi-hop norm bounds (plain Python, no Sage).

A port of Lemur-plus/params/lemur_plus_params.sage (github.com/dingdangdangwhx/
Lemur-plus, commit 8b9b1be) restricted to what a multi-hop bound changes:

  KOTS  : beta_sigma -> MSIS-infinity at 2*beta_sigma + 2*alpha_w*beta_z,
          signature size m*d*ceil(log2(2*beta_sigma+1)) bits.
  HVC   : beta_agg   -> LaBRADOR (Chihuahua) limb configuration and the two
          MSIS-2 collision bounds, opening size.

Everything else is copied from the Sage script: alpha_w = 23, alpha_H = 60,
alpha = 83, beta_z = 6700, eps_hom = 2^-15, RHF target 1.0045, q = q' = 2^32 - 99,
the n/m/omega/kappa ranges, and the vendored PQ-CRYSTALS MSIS estimator.

Not reproduced here:
  * MLWE (KOTS key security) uses the Sage lattice estimator. Its value
    depends only on (m - n) * d, q and alpha_mlwe, none of which a multi-hop
    bound changes. Lemur+ selects m = n + 5 everywhere with RHF_LWE = 1.00421;
    this port accepts only m - n >= 5, where the LWE dimension is at least as
    large with the same q and noise, so the MLWE check can only get easier.
  * The LaBRADOR proof size (measured by an x86-only C benchmark). The search
    objective here is therefore KOTS size + HVC opening size, not
    + proof size; selections can differ from Lemur+'s where the proof size
    would decide. The final Lemur+ signature is KOTS + proof; the opening is
    what intermediate hops forward.

Multi-hop modes for both bounds (inputs bounded by beta_in in infinity norm,
n_coeffs coefficients union-bounded, failure eps per aggregation):
  flat      Lemur+ one-hop:  beta_in * sqrt(2*a*N*ln(2*n_coeffs/eps))
  triangle  Lemur+ eq. (109): first hop as flat over M_1, then x M_l*a per hop
  lemma1    h1-lemma.md Corollary 1: beta_in*sqrt(a^h*N) * t_min(fan-ins)
"""
import argparse
import json
import math
import os
import sys
import time
from fractions import Fraction
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
# A checkout of github.com/dingdangdangwhx/Lemur-plus at commit 8b9b1be (its vendored MSIS
# estimator and LaBRADOR parameter code are imported from there).
EXT = os.environ.get("LEMUR_PLUS_DIR") or sys.exit(
    "set LEMUR_PLUS_DIR to a checkout of github.com/dingdangdangwhx/Lemur-plus at commit 8b9b1be")
sys.path.insert(0, os.path.join(EXT, "params", "msis_estimator"))
sys.path.insert(0, os.path.join(EXT, "labrador", "lemur_plus"))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

from MSIS_security_optimized import MSISParameterSet, MSIS_summarize_attacks  # noqa: E402
from model_BKZ import delta_BKZ  # noqa: E402
from analyze_params import init_proof_search  # noqa: E402
from h1_bound import double_factorial_odd, factorizations, flog, r_profile, P_MAX  # noqa: E402

D = 256
K = 4
SECPAR = 128
Q = 2 ** 32 - 99
RHF = 1.0045
EPS = Fraction(1, 2 ** int(os.environ.get("EPS_LOG2", "15")))   # completeness failure per aggregation; Lemur+ uses 2^-15
ALPHA, ALPHA_MLWE = 83, 1.6
LAB_F = 2                        # LaBRADOR L2 extraction factor
LAB_MAX_RADIX, LAB_INT16_MAX, LAB_RADIX_SAMPLES = 8192, 32767, 64


def ternary_count(d, a):
    return math.comb(d, a) * 2 ** a


ALPHA_W = next(a for a in range(D + 1) if ternary_count(D, a) >= 2 ** SECPAR)
ALPHA_H = next(a for a in range(D + 1)
               if (K - 3) * math.log(ternary_count(D, a)) >= 2 * SECPAR * math.log(2))
BETA_Z = math.ceil(6 * ALPHA * math.sqrt(1 + (K - 1) * ALPHA_H))


# ---------------------------------------------------------------- norm bounds
def bound(beta_in, n, fanins, n_coeffs, mode):
    eps = float(EPS)
    if mode == "flat" or len(fanins) == 1:
        return math.ceil(beta_in * math.sqrt(2 * ALPHA_W * n * math.log(2 * n_coeffs / eps)))
    if mode == "triangle":
        b = beta_in * math.sqrt(2 * ALPHA_W * fanins[0] * math.log(2 * n_coeffs / eps))
        for m in fanins[1:]:
            b *= m * ALPHA_W
        return math.ceil(b)
    if mode == "lemma1":
        r = lemma_r(tuple(fanins))
        lt = min((math.log(n_coeffs / eps) + math.log(double_factorial_odd(p)) + flog(r[p])) / (2 * p)
                 for p in range(1, P_MAX + 1))
        h = len(fanins)
        return math.ceil(beta_in * math.sqrt(ALPHA_W ** h * n) * math.exp(lt))
    raise ValueError(mode)


@lru_cache(maxsize=None)
def lemma_r(fanins):
    return r_profile(list(fanins))


# ---------------------------------------------------------------- MSIS
@lru_cache(maxsize=None)
def msis(q, d, nrows, ncols, beta, norm):
    try:
        res = MSIS_summarize_attacks(MSISParameterSet(d, ncols, nrows, beta, q, norm=norm))
    except Exception:
        return False, None
    if res is None or res[0] is None:
        return False, None
    rhf = round(delta_BKZ(res[0]), 5)
    return rhf <= RHF, rhf


# ---------------------------------------------------------------- KOTS
def kots_candidates(n_sign, fanins, mode):
    best = {}
    for n in range(2, 9):
        for m in range(n + 5, n + 9):                 # m - n >= 5, see module docstring
            bs = bound(BETA_Z, n_sign, fanins, m * D, mode)
            size = m * D * math.ceil(math.log2(2 * bs + 1))
            if n in best and size >= best[n]["size_bits"]:
                continue
            bk = 2 * bs + 2 * ALPHA_W * BETA_Z
            if Q <= 2 * bk:
                continue
            ok, rhf = msis(Q, D, n, m, bk, "linf")
            if not ok:
                continue
            best[n] = {"n": n, "m": m, "beta_sigma": bs, "beta_kots": bk,
                       "rhf_sis_kots": rhf, "size_bits": size}
    return [best[n] for n in sorted(best)]


# ---------------------------------------------------------------- HVC helpers (ported)
def gadget_length(q, base):
    p, ln = 1, 0
    while p < q:
        p *= base
        ln += 1
    return ln


def minimum_eta(q, kappa):
    root = math.ceil(q ** (1 / kappa))
    while root ** kappa < q:
        root += 1
    while root > 1 and (root - 1) ** kappa >= q:
        root -= 1
    if root % 2 == 0:
        root += 1
    return (root - 1) // 2


def balanced_limb_count(b, radix):
    length, power = 1, radix
    while (power - 1) // 2 < b:
        length += 1
        power *= radix
    return length


def signed_limb_bounds(b, length, radix):
    if length == 1:
        return (b,)
    half = radix // 2
    low, high = -b, b
    for _ in range(length - 1):
        low = (low + half) // radix
        high = (high + half) // radix
    return (half,) * (length - 1) + (max(abs(low), abs(high)),)


@lru_cache(maxsize=None)
def labrador_max_normsq(base_rank):
    low, high = 0, min((Q // 125) ** 2, 2 ** 56)
    while low < high:
        mid = (low + high + 1) // 2
        if init_proof_search(base_rank, mid) is not None:
            low = mid
        else:
            high = mid - 1
    return low


def sampled_radices(b, length):
    feas = [r for r in range(2, LAB_MAX_RADIX + 1, 2)
            if balanced_limb_count(b, r) == length
            and max(signed_limb_bounds(b, length, r)) <= LAB_INT16_MAX]
    if len(feas) <= LAB_RADIX_SAMPLES:
        return feas
    idx = {int(round(i * (len(feas) - 1) / (LAB_RADIX_SAMPLES - 1))) for i in range(LAB_RADIX_SAMPLES)}
    idx.update(range(min(8, len(feas))))
    idx.update(range(max(0, len(feas) - 8), len(feas)))
    return [feas[i] for i in sorted(idx)]


def best_labrador_weights(radix, bounds, cap):
    best = None

    def consider(ws):
        nonlocal best
        if any(math.gcd(w, Q) != 1 for w in ws):
            return
        if any(w * b > LAB_INT16_MAX for w, b in zip(ws, bounds)):
            return
        e_d = sum((w * b) ** 2 for w, b in zip(ws, bounds))
        if e_d > cap:
            return
        e_r = sum((Fraction(radix) ** ell / w) ** 2 for ell, w in enumerate(ws))
        cand = (e_d * e_r, e_d, tuple(ws), e_r)
        if best is None or cand < best:
            best = cand

    e0 = bounds[0] ** 2
    if e0 > cap:
        return None
    max_w1 = min(LAB_INT16_MAX // bounds[1], math.isqrt((cap - e0) // bounds[1] ** 2))
    if max_w1 < 1:
        return None
    if len(bounds) == 2:
        z = radix * math.sqrt(e0) / bounds[1]
        c = max(1, min(max_w1, int(round(math.sqrt(z)))))
        for w1 in {1, max_w1} | set(range(max(1, c - 5), min(max_w1, c + 5) + 1)):
            consider((1, w1))
        return best
    i1 = math.sqrt(radix * bounds[0] / bounds[1])
    i2 = radix * math.sqrt(bounds[0] / bounds[2])
    ie = e0 + (i1 * bounds[1]) ** 2 + (i2 * bounds[2]) ** 2
    scale = 1.0
    if ie > cap:
        scale = math.sqrt(max(0.0, cap - e0) / max(1.0, ie - e0))
    centers = {1, max_w1, max(1, min(max_w1, int(round(i1)))),
               max(1, min(max_w1, int(round(scale * i1))))}
    centers |= {1 + int(round(i * (max_w1 - 1) / 16.0)) for i in range(17)}
    w1s = set()
    for c in centers:
        w1s.update(range(max(1, c - 3), min(max_w1, c + 3) + 1))
    for w1 in w1s:
        e01 = e0 + (w1 * bounds[1]) ** 2
        rem = cap - e01
        if rem < bounds[2] ** 2:
            continue
        max_w2 = min(LAB_INT16_MAX // bounds[2], math.isqrt(rem // bounds[2] ** 2))
        if max_w2 < 1:
            continue
        bb = 1.0 + (radix / w1) ** 2
        z = radix ** 2 * math.sqrt(e01) / (bounds[2] * math.sqrt(bb))
        c = max(1, min(max_w2, int(round(math.sqrt(z)))))
        for w2 in {1, max_w2} | set(range(max(1, c - 4), min(max_w2, c + 4) + 1)):
            consider((1, w1, w2))
    return best


@lru_cache(maxsize=None)
def chihuahua_config(d, k, n, tau, omega, kappa, kappap, beta_agg):
    coords = 2 * tau * omega * kappa + k * n * kappap
    best = None
    for length in (2, 3):
        base_rank = 4 * length * coords
        cap_sq = labrador_max_normsq(base_rank)
        energy_cap = cap_sq // (d * coords)
        for radix in sampled_radices(beta_agg, length):
            bounds = signed_limb_bounds(beta_agg, length, radix)
            w = best_labrador_weights(radix, bounds, energy_cap)
            if w is None:
                continue
            product, e_d, ws, e_r = w
            normsq = d * coords * e_d
            rho = math.sqrt(product) / beta_agg
            cand = (rho, length, normsq, radix, bounds, ws, e_d, e_r)
            if best is None or cand[:4] < best[:4]:
                best = cand
    if best is None:
        return None
    rho, length, normsq, radix, bounds, ws, e_d, e_r = best
    extracted = math.ceil(LAB_F * math.sqrt(normsq * e_r))
    return {"radix": radix, "limbs": length, "rho": rho, "global_normsq": normsq,
            "beta_l2": 2 * extracted, "bounds": list(bounds), "weights": list(ws)}


def encoded_size(d, eta, beta_agg, count):
    be = math.ceil(beta_agg / (2 * eta))
    return count * math.ceil(math.log2(2 * be + 1)) * d


def hvc_params(n_sign, fanins, tau, n_kots, mode, verbose=False):
    best = None
    for omega in range(2, 9):
        for kappa in range(2, 9):
            eta = minimum_eta(Q, kappa)
            base = 2 * eta + 1
            if gadget_length(Q, base) != kappa:
                continue
            kp = gadget_length(Q, base)
            # Lemur+'s beta_agg: ln(2d/eps) + ln(2*tau*omega*kappa + k*n*kappa' + 2*tau*omega)
            union = 2 * tau * omega * kappa + K * n_kots * kp + 2 * tau * omega
            beta_agg = bound(eta, n_sign, fanins, D * union, mode)
            size = encoded_size(D, eta, beta_agg, tau * omega * kappa)
            size += D * math.ceil(math.log2(2 * beta_agg + 1)) * tau * omega * kappa
            size += D * math.ceil(math.log2(2 * beta_agg + 1)) * K * n_kots * kp
            if best is not None and size >= best["open_bits"]:
                continue
            if 2 * beta_agg >= Q:
                continue
            cfg = chihuahua_config(D, K, n_kots, tau, omega, kappa, kp, beta_agg)
            if cfg is None:
                continue
            bl2 = cfg["beta_l2"]
            if Q <= max(2 * beta_agg, bl2):
                continue
            ok1, r1 = msis(Q, D, omega, 2 * omega * kappa, bl2, "l2")
            ok2, r2 = msis(Q, D, omega, K * n_kots * kp, bl2, "l2")
            if not (ok1 and ok2):
                continue
            best = {"omega": omega, "kappa": kappa, "eta": eta, "kappa_prime": kp,
                    "beta_agg": beta_agg, "beta_hvc_l2": bl2, "beta_hvc_over_q": bl2 / Q,
                    "rhf_sis_hvc": max(r1, r2), "open_bits": size,
                    "limbs": cfg["limbs"], "radix": cfg["radix"],
                    "digit_bounds": cfg["bounds"], "limb_weights": cfg["weights"]}
    return best


def search(n_sign, fanins, tau, mode, verbose=True):
    t0 = time.time()
    kots = kots_candidates(n_sign, fanins, mode)
    best = None
    for kc in kots:
        hv = hvc_params(n_sign, fanins, tau, kc["n"], mode)
        if hv is None:
            continue
        total = kc["size_bits"] + hv["open_bits"]
        if best is None or total < best["kots"]["size_bits"] + best["hvc"]["open_bits"]:
            best = {"kots": kc, "hvc": hv}
    if verbose:
        print(f"    [{time.time() - t0:5.1f}s] {len(kots)} KOTS ranks pass MSIS", flush=True)
    return best


def kb(bits):
    return bits / 8 / 1024


def message_sizes(fanins, tau, kc, hv, mode):
    """Bytes a node forwards at each level, with the parameters chosen at the root.

    Level 0 is one signer's own signature (KOTS z with ||z|| <= beta_z, opening
    digits <= eta). Level l >= 1 is a plain aggregate over n_l = M_1...M_l signers,
    bounded with the same mode as the root (lemma1 / triangle; flat at l = 1).
    """
    n, m = kc["n"], kc["m"]
    eta, kappa, omega, kp = hv["eta"], hv["kappa"], hv["omega"], hv["kappa_prime"]
    union = 2 * tau * omega * kappa + K * n * kp + 2 * tau * omega

    def size(bs, ba):
        kots = m * D * math.ceil(math.log2(2 * bs + 1))
        op = encoded_size(D, eta, ba, tau * omega * kappa)
        op += D * math.ceil(math.log2(2 * ba + 1)) * tau * omega * kappa
        op += D * math.ceil(math.log2(2 * ba + 1)) * K * n * kp
        return kots + op

    out = [size(BETA_Z, eta)]
    for lvl in range(1, len(fanins) + 1):
        sub = tuple(fanins[:lvl])
        ns = math.prod(sub)
        lmode = "flat" if lvl == 1 else mode
        out.append(size(bound(BETA_Z, ns, sub, m * D, lmode), bound(eta, ns, sub, D * union, lmode)))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tau", type=int, default=12)
    ap.add_argument("--validate", action="store_true", help="reproduce Lemur+ one-hop rows only")
    ap.add_argument("--out", default="lemur_multihop_params")
    ap.add_argument("--only-n", type=int, default=None, help="restrict the multi-hop search to one N")
    args = ap.parse_args()
    print(f"alpha_w = {ALPHA_W}, alpha_H = {ALPHA_H}, beta_z = {BETA_Z}, eps = {EPS}, "
          f"q = 2^32 - 99, RHF target {RHF}, tau = {args.tau}", flush=True)

    rows = []
    if args.validate:
        cases = [(n, (n,), "flat") for n in (1024, 32768, 131072, 1048576)]
    else:
        cases = []
        for n in ((args.only_n,) if args.only_n else (8192, 10_000, 1_048_576)):
            for h in (1, 2, 3, 4):
                f = tuple(factorizations(n, h))
                for mode in (("flat",) if h == 1 else ("triangle", "lemma1")):
                    cases.append((n, f, mode))
    for n, f, mode in cases:
        print(f"N = {n:,}  fan-ins {f}  bound = {mode}", flush=True)
        res = search(n, f, args.tau, mode)
        if res is None:
            print("    no secure parameters with q = 2^32 - 99", flush=True)
            rows.append({"N": n, "fanins": f, "mode": mode, "feasible": False})
            continue
        kc, hv = res["kots"], res["hvc"]
        print(f"    KOTS n={kc['n']} m={kc['m']} beta_sigma={kc['beta_sigma']:,} "
              f"(2^{math.log2(kc['beta_sigma']):.2f}) RHF={kc['rhf_sis_kots']} size={kb(kc['size_bits']):.2f} KB", flush=True)
        print(f"    HVC  omega={hv['omega']} kappa={hv['kappa']} eta={hv['eta']} beta_agg={hv['beta_agg']:,} "
              f"beta_HVC/q={hv['beta_hvc_over_q']:.3f} RHF={hv['rhf_sis_hvc']} "
              f"opening={kb(hv['open_bits']):.0f} KB", flush=True)
        msg = message_sizes(f, args.tau, kc, hv, mode)
        recv = [f[i] * msg[i] for i in range(len(f))]        # bits an aggregator at level i+1 receives
        print("    forwarded per node, KB: " + ", ".join(f"level {i}: {kb(x):.0f}" for i, x in enumerate(msg))
              + f";  largest aggregator inbox: {max(recv) / 8 / 1e6:.1f} MB per round", flush=True)
        rows.append({"N": n, "fanins": f, "mode": mode, "feasible": True, **{f"kots_{k}": v for k, v in kc.items()},
                     **{f"hvc_{k}": v for k, v in hv.items()},
                     "message_bits_by_level": msg, "max_inbox_bits": max(recv)})
    with open(os.path.join(HERE, args.out + (".validate" if args.validate else "") + ".json"), "w") as fh:
        json.dump(rows, fh, indent=1, default=str)
    print("done", flush=True)


if __name__ == "__main__":
    main()
