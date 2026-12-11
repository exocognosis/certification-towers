#!/usr/bin/env python3
"""Hardware-agnostic cost profile of a two-level prover tree for ML-DSA-65 votes.

Counts what can be counted exactly from FIPS 204 and the tree shape: Keccak-f[1600]
permutations, multiplications mod q, range checks, registry memory, and bytes moved per
tier. Wall-clock time is NOT computed: it is (measured prove cost per signature) x
(signatures per prover) + (measured cost of verifying one proof in-circuit) x (fan-in),
and both measured quantities are parameters to be filled by the desktop benchmark.

Run:  python3 -I prover_profile.py [N] [fan_in_L1]
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from paper_numbers import mldsa_verify_cost  # noqa: E402

Q, D, K, L = 8380417, 256, 6, 5
SIG, PK = 3309, 1952
COEFF_BYTES = 4                       # one coefficient mod q in a 32-bit word


def profile(N=10000, fan1=100):
    c = mldsa_verify_cost()
    n1 = -(-N // fan1)                # level-1 provers
    per_sig_range = 2 * c["per_sig_mults"] + c["per_sig_usehint"] + 256 * L
    registry_per_key = (K * L * D + K * D) * COEFF_BYTES + 64      # A-hat, NTT(t1 2^d), tr
    rows = {
        "per signature": {
            "Keccak-f permutations": c["per_sig_perm"],
            "multiplications mod q": c["per_sig_mults"],
            "range checks (>= 2 per product, hint, norm)": per_sig_range,
            "signature bytes in": SIG,
        },
        "per key, once at registration": {
            "Keccak-f permutations": c["per_key_perm"],
            "NTTs": c["per_key_ntt"],
            "registry bytes": registry_per_key,
        },
        f"level-1 prover ({fan1} votes)": {
            "Keccak-f permutations": fan1 * c["per_sig_perm"],
            "multiplications mod q": fan1 * c["per_sig_mults"],
            "range checks": fan1 * per_sig_range,
            "vote bytes in": fan1 * SIG,
            "registry bytes read": fan1 * registry_per_key,
            "output": "one proof (size pi, system-dependent)",
        },
        f"level-2 prover ({n1} level-1 proofs)": {
            "in-circuit proof verifications": n1,
            "bytes in": f"{n1} x pi",
            "output": "one proof (size pi)",
        },
        f"whole tree, N={N}": {
            "Keccak-f permutations": N * c["per_sig_perm"],
            "multiplications mod q": N * c["per_sig_mults"],
            "range checks": N * per_sig_range,
            "registry (all keys)": N * registry_per_key,
            "level-1 provers": n1,
            "bytes every node downloads": "pi (one final proof)",
        },
    }
    return rows


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    f = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    for tier, d in profile(N, f).items():
        print(tier)
        for k_, v in d.items():
            print(f"  {k_:45s} {v:,}" if isinstance(v, int) else f"  {k_:45s} {v}")
