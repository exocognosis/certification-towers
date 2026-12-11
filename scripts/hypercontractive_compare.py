#!/usr/bin/env python3
"""Cascade domination against the Bonami-Beckner (hypercontractive) bound.

Conditional on the weights' supports, a root coefficient of a depth-h aggregate is a
homogeneous multilinear polynomial of degree h in the Rademacher signs: each root-to-leaf
path picks one support position per level, distinct paths give distinct monomials, and
each coefficient is a leaf coefficient. Its conditional variance is therefore at most
alpha^h n_h beta^2 = sigma_h^2 for inputs bounded by beta, and Bonami-Beckner gives
||Y||_q <= (q-1)^(h/2) sigma_h for every real q >= 2. The tail factor is then
min_q (m d / eps)^(1/q) (q-1)^(h/2), against the cascade's
min_p ((m d / eps) (2p-1)!! E[Z_h^p])^(1/(2p)) (contraction-hypothesis/h1_bound.py).

Run:  python3 -I hypercontractive_compare.py
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # h1_bound.py sits alongside
import h1_bound as hb  # noqa: E402

LOG2_LIMIT = math.log2((hb.Q / 2 - 2 * hb.ALPHA * hb.BETA_Z) / 2)   # Lemur+ modulus limit on beta


def t_bonami(h, eps=hb.EPS):
    md = hb.M_COMP * hb.D
    best = min((math.log(md / eps) / q + h / 2 * math.log(q - 1), q)
               for q in (2 + i / 100 for i in range(40000)))
    return math.exp(best[0]), best[1]


def main():
    print(f"modulus limit: log2 beta < {LOG2_LIMIT:.2f}; eps = {hb.EPS:.3e} per aggregation")
    for n, shapes in ((10_000, [(10000,), (100, 100), (20, 20, 25), (10, 10, 10, 10)]),
                      (8192, [(8192,), (64, 128), (16, 16, 32), (8, 8, 8, 16)]),
                      (1_048_576, [(1048576,), (1024, 1024), (64, 128, 128), (32, 32, 32, 32)])):
        for f in shapes:
            h = len(f)
            t, p = hb.t_min(hb.r_profile(list(f)))
            tb, q = t_bonami(h)
            lsig = math.log2(hb.BETA_Z) + 0.5 * math.log2(hb.ALPHA ** h * n)
            lc, lb = math.log2(t) + lsig, math.log2(tb) + lsig
            print(f"  N={n:>9,} h={h} {str(f):>20}: cascade 2^{lc:.2f} (p={p}), "
                  f"hypercontractive 2^{lb:.2f} (q={q:.1f}), difference {lb - lc:.2f} bits, "
                  f"fits modulus: {lc < LOG2_LIMIT} / {lb < LOG2_LIMIT}")


if __name__ == "__main__":
    main()
