#!/usr/bin/env python3
"""Exact numbers for the three new results of the certification-towers paper.

1. Cascade domination (multi-hop lattice aggregation): r_h(p) of the moment
   recursion equals E[Z_h^p] for the normalized chi-square cascade
   Z_1 = 1, Z_l = (1/M_l) sum_{c<M_l} Z_{l-1}^(c) g_c^2.
   We check the identity on the second moment in closed form, print the
   Kahane-Peyriere fan-in thresholds M > ((2p-1)!!)^(1/(p-1)), and the
   depth-uniform second-moment fixed point 2/(M-3).
2. Strong min-entropy of HighBits(A y): exact distribution of
   d = sum over 256 NTT slots of dim ker of a uniform 5x5 matrix over F_q,
   and H_inf >= 1280*log2(2*gamma1/(2*gamma2+1)) - d*log2(2*gamma1).
3. Renormalized hint operator: sum_{i<=L} (Lambda^2/rho^2)^i for the
   additive tree, and the flooding cost in bits.
4. Rejected-attempt simulation, classical ROM and QROM:
   classical 6 A (q+A) 2^-H (Corollary cor:batch); QROM
   A (sqrt((q+A) 2^-H) + (q+A) 2^-H / 2)   [GHHM21 Thm 1, program every attempt]
   + 2 q sqrt(A 2^-H / p0)                  [fixed-permutation O2H, unprogram rejected]
   with p0 = 1 - P_z the minimum rejection probability given c; Barbosa et al.'s
   key-averaged operating points (eps + delta) at the same budgets; and the
   per-signature abort probability of an attempt cap B.

Run:  python3 -I new_results.py
"""
from fractions import Fraction
from math import comb, exp, log2, factorial

Q = 8380417
GAMMA1 = 2 ** 19
GAMMA2 = (Q - 1) // 32


def lg(x):
    x = Fraction(x)
    return log2(x.numerator) - log2(x.denominator)


def dfact(k):
    out = 1
    for i in range(1, 2 * k, 2):
        out *= i
    return out


# ------------------------------------------------------------ 1. cascades
def cascade_second_moment(fanins):
    """E[Z_h^2] - 1 by e_l = (3 e_{l-1} + 2) / M_l, e_1 = 0 (leaf->root fan-ins)."""
    e = Fraction(0)
    for m in fanins[1:]:
        e = (3 * e + 2) / Fraction(m)
    return e


def r_profile(fanins, pmax):
    """r_h(p) from the moment recursion (as in h1_bound.py), exact."""
    r = [Fraction(1)] * (pmax + 1)
    for m in fanins[1:]:
        a = [Fraction(dfact(k)) * r[k] / (factorial(k) * m ** k) for k in range(pmax + 1)]
        b = [Fraction(0)] * (pmax + 1)
        b[0] = Fraction(1)
        for n in range(1, pmax + 1):
            acc = Fraction(0)
            for k in range(1, n + 1):
                acc += ((m + 1) * k - n) * a[k] * b[n - k]
            b[n] = acc / n
        r = [factorial(p) * b[p] for p in range(pmax + 1)]
    return r


def cascade_moments_direct(fanins, pmax):
    """E[Z_h^p] computed directly from the cascade definition, exact.

    Z_l = (1/M) sum_c X_c with X_c = Z_{l-1}^(c) g_c^2 iid, E[X^k] = (2k-1)!! E[Z_{l-1}^k].
    E[(sum X_c)^p] by the multinomial theorem over the M iid copies.
    """
    mom = [Fraction(1)] * (pmax + 1)            # Z_1 = 1
    for m in fanins[1:]:
        x = [Fraction(dfact(k)) * mom[k] for k in range(pmax + 1)]
        # power sums of M iid copies via exponential generating functions
        egf = [x[k] / factorial(k) for k in range(pmax + 1)]
        acc = [Fraction(1)] + [Fraction(0)] * pmax
        for _ in range(m):
            new = [Fraction(0)] * (pmax + 1)
            for i, a in enumerate(acc):
                if a == 0:
                    continue
                for j in range(pmax + 1 - i):
                    new[i + j] += a * egf[j]
            acc = new
        mom = [factorial(p) * acc[p] / Fraction(m) ** p for p in range(pmax + 1)]
    return mom


def kp_threshold(p):
    """Smallest integer fan-in M with (2p-1)!! < M^(p-1) (Kahane-Peyriere at order p)."""
    m = 2
    while not dfact(p) < m ** (p - 1):
        m += 1
    return m


# ------------------------------------------------------- 2. min-entropy
def rank_count(n, r, q):
    """Number of n x n matrices over F_q of rank r."""
    num = 1
    for i in range(r):
        num *= (q ** n - q ** i) ** 2
    den = 1
    for i in range(r):
        den *= q ** r - q ** i
    return num // den


def kernel_dim_tail(n=5, slots=256, q=Q, dmax=20):
    """Exact Pr[sum of kernel dims over `slots` iid uniform n x n matrices >= D]."""
    total = q ** (n * n)
    pk = [Fraction(rank_count(n, n - j, q), total) for j in range(n + 1)]
    assert sum(pk) == 1
    dist = [Fraction(1)] + [Fraction(0)] * dmax           # truncated at dmax; mass above kept separately
    over = Fraction(0)
    for _ in range(slots):
        new = [Fraction(0)] * (dmax + 1)
        new_over = over                                    # once above dmax, stays above
        for d0, a in enumerate(dist):
            if a == 0:
                continue
            for j, b in enumerate(pk):
                if d0 + j <= dmax:
                    new[d0 + j] += a * b
                else:
                    new_over += a * b
        dist, over = new, new_over
    tails = {}
    acc = over
    for D in range(dmax, -1, -1):
        acc += dist[D]
        tails[D] = acc                                     # Pr[d >= D]
    return tails


def min_block_defect(rows=6, cols=5, slots=256, q=Q):
    """Exact Pr[d >= 1] for d = min over the `rows` blocks (drop one row) of the summed
    kernel dims, i.e. every block is singular in some slot. Per slot: rank < cols makes
    every block singular; rank = cols leaves a left kernel spanned by a uniform projective
    point c, and the block dropping row r is singular iff c_r = 0. Inclusion-exclusion
    over the set of blocks that are never singular."""
    p_full = Fraction(1)
    for i in range(cols):
        p_full *= 1 - Fraction(q) ** (i - rows)
    npts = Fraction(q ** rows - 1, q - 1)

    def none_singular(t):                                  # Pr[no block of a fixed t-set singular in one slot]
        if t == 0:
            return Fraction(1)
        return p_full * Fraction((q - 1) ** t * q ** (rows - t), q - 1) / npts
    return sum((-1) ** t * comb(rows, t) * none_singular(t) ** slots for t in range(rows + 1))


H1 = 1280 * log2(2 * GAMMA1 / (2 * GAMMA2 + 1))
PER_DIM = log2(2 * GAMMA1)


# -------------------------------------------------------- 3. hint operator
def hint_factor(lam2, rho2, L):
    return sum((Fraction(lam2) / Fraction(rho2)) ** i for i in range(L + 1))


def main():
    print("== 1. cascade domination ==")
    for fan in ([4096], [64, 64], [16, 16, 16], [8, 8, 8, 8], [100, 100], [20, 20, 25]):
        r = r_profile(fan, 8)
        m = cascade_moments_direct(fan, 8)
        assert r == m, (fan, r, m)
        e = cascade_second_moment(fan)
        assert e == r[2] - 1
        print(f"  fan-ins {fan}: r_h(p) == E[Z_h^p] for p<=8; E Z^2 - 1 = {float(e):.5f};"
              f" kurtosis limit 3(E Z^2)-3 = {float(3*e):.4f}")
    print("  Kahane-Peyriere: depth-uniform E[Z^p] iff M > ((2p-1)!!)^(1/(p-1)); smallest M:")
    for p in (2, 4, 8, 16, 21, 24, 32):
        print(f"    p={p:2d}: M >= {kp_threshold(p)}")
    for M in (4, 8, 20, 100):
        print(f"  fixed point of E Z^2 - 1 at fan-in {M}: 2/(M-3) = {2/(M-3):.4f}")

    print("\n== 2. strong min-entropy of HighBits(Ay), ML-DSA-65 ==")
    print(f"  one-row bound (Lemma minent(a)): {256*log2(2*GAMMA1/(2*GAMMA2+1)):.2f} bits")
    print(f"  five-row bound with kernel dim d: {H1:.2f} - {PER_DIM:.0f} d bits")
    tails = kernel_dim_tail()
    for D in (1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 16):
        print(f"    Pr[d >= {D:2d}] = 2^{lg(tails[D]):8.2f};  H_inf at d <= {D-1:2d}: {H1 - PER_DIM*(D-1):7.1f}")
    pmin = min_block_defect()
    print(f"  (tails above: one fixed 5-row block I, d = d_I; Pr[d_I >= 1] = 2^{lg(tails[1]):.4f})")
    print(f"  bad-seed rule, d = min_I d_I over the 6 blocks: Pr[d >= 1] = 2^{lg(pmin):.4f}"
          f";  conditioning on d = 0 costs log2(1/(1-p)) = {-log2(1 - float(pmin)):.2e} bits")

    print("\n== 3. renormalized hint operator (additive tree, Lambda^2 = k) ==")
    for k in (2, 3, 5):
        for c in (1, 2, 4):
            rho2 = c * k
            for L in (4, 9, 16):
                f = hint_factor(k, rho2, L)
                print(f"  k={k} rho^2={c}k L={L:2d}: factor {float(f):6.3f}"
                      f"  (+{0.5*lg(f):.2f} bits flooding; root growth rho^L = 2^{0.5*L*log2(rho2):.1f})")
    rej_section()


def lg_sum(*ls):
    """log2 of a sum of terms given by their log2."""
    m = max(ls)
    return m + log2(sum(2 ** (l - m) for l in ls))


def rej_terms(H, lgA, lgq):
    """log2 of the classical and QROM rejected-attempt terms."""
    beta = 49 * 4
    pz = Fraction(2 * (GAMMA1 - beta) - 1, 2 * GAMMA1) ** 1280
    lgp0 = lg(1 - pz)
    lgqA = lg_sum(lgq, lgA)
    classical = log2(6) + lgA + lgqA - H
    ghhm = lgA + lg_sum(0.5 * (lgqA - H), lgqA - H - 1)
    o2h = 1 + lgq + 0.5 * (lgA - H - lgp0)
    return classical, ghhm, o2h, lg_sum(ghhm, o2h), float(1 - pz)


def rej_section():
    print("\n== 4. rejected-attempt simulation: classical ROM vs QROM ==")
    # 1028: Barbosa et al. (ePrint 2023/246), App. A, Fig. 11, corank <= 11 except w.p. 2^-209
    for H, name in ((H1, "five-row, d=0"), (1028, "Barbosa et al. App. A"),
                    (256 * log2(2 * GAMMA1 / (2 * GAMMA2 + 1)), "one-row")):
        for lgA, lgq in ((64, 64), (40, 64), (64, 128)):
            c, g, o, t, p0 = rej_terms(H, lgA, lgq)
            print(f"  H={H:7.2f} ({name}) A=2^{lgA} q=2^{lgq}: classical 2^{c:8.1f};"
                  f" QROM GHHM 2^{g:8.1f} + O2H 2^{o:8.1f} = 2^{t:8.1f}   (p0={p0:.4f})")
    # Barbosa et al.'s own operating points: key-averaged eps conditioned on
    # Gamma_I plus the additive bad-key term delta = Pr[not Gamma_I]
    # (App. A.3 text for I=11, Fig. 12 for I=19, 44; ML-DSA-65 = NIST3).
    # Linear terms use E[eps]; sqrt terms use sqrt(E[eps]) (Jensen).
    lgp0 = lg(1 - Fraction(2 * (GAMMA1 - 196) - 1, 2 * GAMMA1) ** 1280)
    lgqA = lg_sum(64, 64)

    def barbosa_route(lgdelta, lgeps):
        c = log2(6) + 64 + lgqA + lgeps
        g = 64 + lg_sum(0.5 * (lgqA + lgeps), lgqA + lgeps - 1)
        o = 1 + 64 + 0.5 * (64 + lgeps - lgp0)
        return lg_sum(c, lgdelta), lg_sum(g, o, lgdelta)

    print("  Barbosa et al. published operating points (key-averaged eps + delta), A=q=2^64:")
    for I, lgdelta, lgeps in ((11, -209, -1213), (19, -362, -1180), (44, -867, -1108)):
        c, t = barbosa_route(lgdelta, lgeps)
        print(f"    Gamma_{I}: classical 2^{c:8.1f}; QROM 2^{t:8.1f}")
    # Their trade-off optimized over the corank bound I, which they leave
    # unexploited: delta_I = Pr[d > I] exactly, and the conditional average of
    # 2^-eta_i with eta_i = 1280 lg((2g1-1)/(2g2+1)) - i lg q (their eq. (21)).
    dmax = 72                     # both optima lie well below; the bound rises past I ~ 50
    # exact law of d over 256 = 2^8 slots by repeated squaring, truncated at dmax
    total = Q ** 25
    dist = [Fraction(rank_count(5, 5 - j, Q), total) for j in range(6)]
    for _ in range(8):
        dist = [sum(dist[i] * dist[k - i] for i in range(max(0, k - len(dist) + 1), min(k, len(dist) - 1) + 1))
                for k in range(min(2 * len(dist) - 1, dmax + 1))]
    tails = {D: 1 - sum(dist[:D]) for D in range(dmax + 1)}
    # (checked once against the sequential kernel_dim_tail: same optima, 2026-10-22)
    eta0 = 1280 * log2((2 * GAMMA1 - 1) / (2 * GAMMA2 + 1))
    rows = []
    for I in range(dmax - 1):
        terms = [lg(tails[i] - tails[i + 1]) - (eta0 - i * log2(Q))
                 for i in range(I + 1) if tails[i] > tails[i + 1]]
        lgeps = lg_sum(*terms) - lg(1 - tails[I + 1])
        rows.append((I, *barbosa_route(lg(tails[I + 1]), lgeps)))
    bc = min(rows, key=lambda r: r[1])
    bq = min(rows, key=lambda r: r[2])
    print(f"  Barbosa et al. optimized over I: classical 2^{bc[1]:8.1f} (I={bc[0]});"
          f" QROM 2^{bq[2]:8.1f} (I={bq[0]})")
    # Devevey et al. (ePrint 2023/245) Thm 10 QROM form, (3A/2) sqrt((A+q+1) 2^-H),
    # which needs a simulator for aborted commitments that ML-DSA is not known
    # to have (hypothetical); against ours, which unprograms instead.
    for lgq in (64, 128, 192):
        dev = log2(1.5) + 64 + 0.5 * (lg_sum(64, lgq, 0) - H1)
        ours = rej_terms(H1, 64, lgq)[3]
        print(f"  A=2^64 q=2^{lgq}: aborted-commitment route 2^{dev:7.1f} (hypothetical);"
              f" unprogramming route 2^{ours:7.1f}")
    # Per-signature attempt cap kappa_max (B below): abort probability (1-acc)^B, heuristic
    # acceptance (z-check exact x low-bits heuristic) and the measured 66/390.
    pz = Fraction(2 * (GAMMA1 - 196) - 1, 2 * GAMMA1) ** 1280
    for name, acc in (("heuristic", float(pz) * exp(-256 * 6 * 196 / GAMMA2)), ("measured", 66 / 390)):
        for B in (256, 512):
            print(f"  cap kappa_max={B}: Pr[abort per signature] = 2^{B * log2(1 - acc):7.1f} ({name}, acc={acc:.3f})")


if __name__ == "__main__":
    main()
