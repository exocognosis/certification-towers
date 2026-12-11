#!/usr/bin/env python3
"""Exact evaluation of the multi-hop moment bound (Lemma 1 of h1-lemma.md).

Lemma 1. Let every merge multiply each child by an independent weight drawn
uniformly from T_a = {f in Z[X]/(X^d+1) : ||f||_inf = 1, ||f||_1 = a}, and let
the leaves satisfy ||x_i||_inf <= beta. For a node at height l whose children
are at height l-1 (fan-in M_l), every coefficient Y[t] satisfies
    E[Y[t]^(2p)] <= (2p-1)!! * sigma_l^(2p) * r_l(p),
    sigma_l^2   = a^l * n_l * beta^2,      n_l = M_1 * ... * M_l,
    r_1(p)      = 1,
    r_l(p)      = p! [y^p] ( sum_k (2k-1)!! r_{l-1}(k) y^k / (k! M_l^k) )^{M_l}.

Corollary. For an aggregate with m ring components (d coefficients each),
    P[ ||Y_root||_inf > t * sigma_h ] <= m * d * min_p (2p-1)!! r_h(p) / t^(2p).

Everything up to r_h(p) is exact rational arithmetic (fractions.Fraction);
only the final minimisation over p uses logarithms of exact integers.

Inputs from Lemur+ (ePrint 2026/2054): a = 23, beta_z = 6700, q = 2^32 - 99,
d = 256, m = 10 (Table 5, N = 2^13 row), and the one-hop level
L = ln(2md/eps) = 18.938 read off Table 5, so eps = 2md * e^(-L).
"""
import math
import sys
from fractions import Fraction

ALPHA = 23
BETA_Z = 6700
Q = 2 ** 32 - 99
D = 256
M_COMP = 10
L_PUB = 18.938
EPS = 2 * M_COMP * D * math.exp(-L_PUB)
BETA_MAX = (Q / 2 - 2 * ALPHA * BETA_Z) / 2
P_MAX = 48


def double_factorial_odd(k):
    """(2k-1)!! with (-1)!! = 1."""
    out = 1
    for i in range(1, 2 * k, 2):
        out *= i
    return out


def power_series_pow(a, m, n_terms):
    """Coefficients of A(y)^m up to y^(n_terms-1), A(0) = 1 (J.C.P. Miller)."""
    assert a[0] == 1
    b = [Fraction(0)] * n_terms
    b[0] = Fraction(1)
    for n in range(1, n_terms):
        acc = Fraction(0)
        for k in range(1, min(n, len(a) - 1) + 1):
            acc += ((m + 1) * k - n) * a[k] * b[n - k]
        b[n] = acc / n
    return b


def next_r(r_prev, m):
    a = [Fraction(double_factorial_odd(k)) * r_prev[k] / (math.factorial(k) * m ** k)
         for k in range(P_MAX + 1)]
    b = power_series_pow(a, m, P_MAX + 1)
    return [math.factorial(p) * b[p] for p in range(P_MAX + 1)]


def r_profile(fanins):
    """r_h(p), p = 0..P_MAX, for leaf-to-root fan-ins (M_1, ..., M_h)."""
    r = [Fraction(1)] * (P_MAX + 1)          # r_1 = 1 whatever M_1 is
    for m in fanins[1:]:
        r = next_r(r, m)
    return r


def flog(x):
    if isinstance(x, Fraction):
        return math.log(x.numerator) - math.log(x.denominator)
    return math.log(x)


def t_min(r, eps=EPS):
    """Smallest t with m*d*min_p (2p-1)!! r(p) / t^(2p) <= eps, and the p used."""
    best = None
    for p in range(1, P_MAX + 1):
        lt = (math.log(M_COMP * D / eps) + math.log(double_factorial_odd(p)) + flog(r[p])) / (2 * p)
        if best is None or lt < best[0]:
            best = (lt, p)
    return math.exp(best[0]), best[1]


def sanity_checks():
    # level 2 has the closed form r_2(p) = prod_{i<p} (1 + 2i/M)
    for m in (8, 20, 64, 100):
        r2 = r_profile([7, m])
        for p in range(P_MAX + 1):
            closed = Fraction(1)
            for i in range(p):
                closed *= Fraction(m + 2 * i, m)
            assert r2[p] == closed, (m, p)
    # fourth moment: excess kurtosis bound 3 * r_2(2) - 3 = 6 / M
    assert 3 * r_profile([5, 64])[2] - 3 == Fraction(6, 64)
    print("sanity: r_2(p) = prod_{i<p}(1 + 2i/M) holds exactly; excess-kurtosis bound at M = 64 is 6/64")


def factorizations(n, h):
    """A balanced exact factorisation of n into h fan-ins (largest at the top)."""
    if h == 1:
        return [n]
    target = round(n ** (1 / h))
    for spread in range(0, n):
        for m in sorted({target - spread, target + spread}):
            if m >= 2 and n % m == 0:
                rest = factorizations(n // m, h - 1)
                if rest:
                    return sorted([m] + rest)
    return None


def main():
    sanity_checks()
    t_chernoff = math.sqrt(2 * L_PUB)
    t_gauss_moment, p_g = t_min([Fraction(1)] * (P_MAX + 1))
    print(f"\nLemur+ inputs: alpha = {ALPHA}, beta_z = {BETA_Z}, d = {D}, m = {M_COMP}, "
          f"eps = 2md*e^-L = {EPS:.3e} (L = {L_PUB})")
    print(f"one-hop tail factor: Chernoff (Lemur+ Lemma 2.1) sqrt(2L) = {t_chernoff:.3f};"
          f" moment method with Gaussian moments = {t_gauss_moment:.3f} (p = {p_g})")
    print(f"modulus limit: 2*beta + 2*alpha*beta_z < q/2  ->  log2 beta < {math.log2(BETA_MAX):.2f}\n")

    header = (f"{'N':>9} {'h':>2} {'fan-ins (leaf..root)':>24} {'t (Lemma 1)':>11} {'p*':>3} "
              f"{'log2 B: Lemma 1':>16} {'heuristic H1':>13} {'per-hop conc':>13} {'triangle':>9} {'fits?':>6}")
    print(header)
    rows = []
    for n in (2 ** 13, 10_000, 2 ** 20):
        for h in (1, 2, 3, 4, 5):
            f = factorizations(n, h)
            if f is None:
                continue
            r = r_profile(f)
            t, p = t_min(r)
            sigma = BETA_Z * math.sqrt(ALPHA ** h * n)
            b_rig = sigma * t
            b_heur = sigma * t_chernoff
            # per-hop concentration and triangle, as in contraction_lemur_params.py
            first = BETA_Z * math.sqrt(2 * ALPHA * f[0] * L_PUB)
            conc, tri = first, first
            for m in f[1:]:
                conc *= math.sqrt(2 * ALPHA * m * L_PUB)
                tri *= m * ALPHA
            fits = 2 * b_rig + 2 * ALPHA * BETA_Z < Q / 2
            rows.append((n, h, f, t, p, b_rig, b_heur, conc, tri, fits))
            print(f"{n:>9,} {h:>2} {str(tuple(f)):>24} {t:>11.3f} {p:>3} "
                  f"{math.log2(b_rig):>16.2f} {math.log2(b_heur):>13.2f} {math.log2(conc):>13.2f} "
                  f"{math.log2(tri):>9.2f} {'yes' if fits else 'NO':>6}")
        print()
    print("t (Lemma 1) is the proved tail factor: B = t * sigma_h with sigma_h = beta_z*sqrt(a^h N).")
    print("heuristic H1 uses sqrt(2L) at every depth; the gap between the two columns is the")
    print("price of the worst-case (Minkowski) step, which holds for ANY inputs with ||x||_inf <= beta.")
    print("'fits' compares the proved bound with q/2 only; MSIS hardness at that bound is not re-estimated.")
    return rows


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
