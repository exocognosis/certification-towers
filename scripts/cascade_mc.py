#!/usr/bin/env python3
"""Independent Monte Carlo of the normalized chi-square cascade Z_h (fan-ins leaf->root),
compared with the exact moments E[Z_h^p] from the moment recursion (p = 2, 3, 4)."""
import sys, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__file__))
from new_results import r_profile

def sample(fanins, n, rng):
    z = np.ones(n)
    for m in fanins[1:]:
        # n independent nodes, each averaging m children Z^(c) g_c^2; children Z drawn by
        # resampling the previous level's population (iid copies)
        child = z[rng.integers(0, len(z), size=(n, m))] if m > 0 else None
        g2 = rng.standard_normal((n, m)) ** 2
        z = (child * g2).mean(axis=1)
    return z

rng = np.random.default_rng(1)
for fan in ([64, 64], [20, 20, 25], [8, 8, 8, 8]):
    z = sample(fan, 400_000, rng)
    r = r_profile(fan, 4)
    print(fan, " ".join(f"p={p}: MC {np.mean(z**p):.4f} exact {float(r[p]):.4f}" for p in (2, 3, 4)))
