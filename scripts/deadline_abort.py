#!/usr/bin/env python3
"""Abort-adjusted signing deadline (prop:deadline, sec-keysetup): smallest j with
J * (a + (1-a) * beta^S)^j <= 2^-20, kappa_max = S*j; beta = 0.865 (1 - Wilson lower bound of
acceptance), S = 8, J = 7. a = phase-a abort rate: 0.2, gate4's 21/51, and its Wilson 95% upper bound.
Run: python3 -I deadline_abort.py"""
from math import sqrt

BETA, S, J, TARGET = 0.865, 8, 7, 2 ** -20


def wilson(k, n, z=1.96):
    p, d = k / n, 1 + z * z / n
    c, r = p + z * z / (2 * n), z * sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return (c - r) / d, (c + r) / d


def least_j(a):
    j = 1
    while J * (a + (1 - a) * BETA ** S) ** j > TARGET:
        j += 1
    return j


for name, a in (("a = 0.2", 0.2), ("a = 21/51", 21 / 51), ("a = Wilson upper of 21/51", wilson(21, 51)[1])):
    j = least_j(a)
    print(f"{name:<28} a = {a:.4f}  j = {j}  kappa_max >= {S * j}")
