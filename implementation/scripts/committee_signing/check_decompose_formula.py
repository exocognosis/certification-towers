"""Exhaustive check of the bit-level Decompose formula used inside the MPC.

For every r in [0, q) the MPC knows the bits of r. It computes:
  x = r + gamma2 - 1              (24-bit integer; a public-constant adder)
  a = x >> 19, b = (x >> 9) & 1023, s = a + b, e = [s >= 1023]
  m = a + e                       (= floor(x / 2 gamma2), in [0, 16])
  r1 = m mod 16                   (the low 4 bits of m; handles FIPS's wrap)
  wrap = [m == 16]
  u = 512 * ((s + e) mod 1024) + (x & 511)   (= x mod 2 gamma2)
  lowbits_ok = [u >= beta + wrap] and [u <= 2 gamma2 - beta - 2]
It must hold that r1 == HighBits(r) and lowbits_ok == (|LowBits(r)| < gamma2 - beta),
and that LowBits(r) == u - (gamma2 - 1) - wrap.

The second part runs the MPC program's own bit-level code (its adders, decompose
and low_bits_ok, taken from mldsa65_sign_attempt.mpc) on the integer bits of every
r, with bit_decompose and less_than (MP-SPDZ's BITLT) replaced by their plain
definitions. Every intermediate value is a small integer, so this integer
evaluation equals the evaluation over Z_q. An optional argument names another
copy of the program to check.
"""
import ast
import pathlib
import sys

import numpy as np

Q = 8380417
GAMMA2 = (Q - 1) // 32
BETA = 196
PROGRAM = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else \
    pathlib.Path(__file__).resolve().parents[2] / "mpc" / "Programs" / "Source" / "mldsa65_sign_attempt.mpc"

r = np.arange(Q, dtype=np.int64)
# FIPS 204 Decompose (Algorithm 36)
r0 = r % (2 * GAMMA2)
r0 = np.where(r0 > GAMMA2, r0 - 2 * GAMMA2, r0)
wrap_ref = (r - r0) == Q - 1
r1_ref = np.where(wrap_ref, 0, (r - r0) // (2 * GAMMA2))
r0_ref = np.where(wrap_ref, r0 - 1, r0)
ok_ref = np.abs(r0_ref) < GAMMA2 - BETA

x = r + GAMMA2 - 1
assert x.max() < 1 << 24
a = x >> 19
b = (x >> 9) & 1023
s = a + b
e = (s >= 1023).astype(np.int64)
m = a + e
r1 = m & 15
wrap = (m == 16).astype(np.int64)
u = 512 * ((s + e) & 1023) + (x & 511)
lowbits = u - (GAMMA2 - 1) - wrap
ok = (u >= BETA + wrap) & (u <= 2 * GAMMA2 - BETA - 2)

assert np.array_equal(m, x // (2 * GAMMA2)), "m"
assert np.array_equal(u, x % (2 * GAMMA2)), "u"
assert np.array_equal(r1, r1_ref), "r1"
assert np.array_equal(wrap.astype(bool), wrap_ref), "wrap"
assert np.array_equal(lowbits, r0_ref), "r0"
assert np.array_equal(ok, ok_ref), "low-bits check"
assert a.max() <= 16 and s.max() < 1 << 11
print(f"Decompose formula matches FIPS 204 for all {Q:,} values of r "
      f"(wrap cases: {int(wrap.sum()):,}; low-bits rejections: {int((~ok).sum()):,})")


# --- the MPC program's own circuit ---------------------------------------------------

def bits_of(v, n=23):
    return [((v >> i) & 1).astype(np.int8) for i in range(n)]


def compose(bits):
    return sum(np.asarray(bit, dtype=np.int64) << i for i, bit in enumerate(bits))


def is_bit(v):
    v = np.asarray(v)
    return bool(((v == 0) | (v == 1)).all())


tree = ast.parse(PROGRAM.read_text())
circuit = [node for node in tree.body
           if isinstance(node, ast.FunctionDef) and node.name not in ("bit_decompose", "less_than")]
namespace = {"Q": Q, "GAMMA2": GAMMA2, "BETA": BETA, "bit_decompose": bits_of,
             "less_than": lambda bits, k: (compose(bits) < k).astype(np.int8)}
exec(compile(ast.Module(body=circuit, type_ignores=[]), str(PROGRAM), "exec"), namespace)

CHUNK = 1 << 20
for start in range(0, Q, CHUNK):
    part = slice(start, min(start + CHUNK, Q))
    r1_bits, wrap_bit, u_bits = namespace["decompose"](r[part])
    ok_bit = namespace["low_bits_ok"](u_bits, wrap_bit)
    assert len(r1_bits) == 4 and len(u_bits) == 19, "output widths"
    assert all(is_bit(v) for v in r1_bits + u_bits + [wrap_bit, ok_bit]), "non-bit output"
    assert np.array_equal(compose(r1_bits), r1_ref[part]), "circuit r1"
    assert np.array_equal(np.asarray(wrap_bit, dtype=bool), wrap_ref[part]), "circuit wrap"
    assert np.array_equal(compose(u_bits), u[part]), "circuit u"
    assert np.array_equal(np.asarray(ok_bit, dtype=bool), ok_ref[part]), "circuit low-bits check"
    if "low" in namespace["decompose"].__code__.co_varnames:
        high_bits, high_wrap, none = namespace["decompose"](r[part], low=False)
        assert none is None and np.array_equal(compose(high_bits), r1_ref[part]), "circuit r1 (low=False)"
        assert np.array_equal(np.asarray(high_wrap, dtype=bool), wrap_ref[part]), "circuit wrap (low=False)"
print(f"The MPC program's decompose and low_bits_ok match FIPS 204 for all {Q:,} values of r")
