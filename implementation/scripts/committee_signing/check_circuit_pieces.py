"""P8 (route note): run the signing program's own code for its FIPS 204 pieces in the clear.

check_decompose_formula.py covers Decompose, HighBits, LowBits and the r0 check exhaustively.
This covers the rest of P8 that is a fixed function of its inputs, by executing the
program's own source (taken from mldsa65_sign_attempt.mpc with ast) over a numpy stand-in
for MP-SPDZ's sint, whose arithmetic is mod q exactly as the field's:

  * Keccak-f[1600] and SHAKE256 (shake256_bits), both theta variants, against hashlib, at
    the program's own input shape (512 + 6144 bits in, 384 out) and at every message length
    in bytes from 0 to 300, so every padding case and one to three absorbed blocks;
  * the norm check [||z|| < gamma1 - beta], exhaustively over all q values of z, as the
    program computes it (bits of z + gamma1 - beta - 1, then [value < 2(gamma1 - beta) - 1]);
  * MakeHint, as the program computes it (h = OR of the XOR of the four r1 bits of v and of
    v + c t0), against FIPS 204 MakeHint(-c t0, v + c t0), exhaustively over every pair
    of r1 values and on 2^22 random (v, c t0) pairs through the program's decompose;
  * the nibble rejection of ExpandS (eta = 4) and the mask map y = bits - (gamma1 - 1),
    exhaustively.

What it does not cover: the MPC protocol itself (the program run as an MPC), the opening
and storage schedule, NTT and matrix products (covered by the byte-identical audit runs),
and phase b's binding checks (P8', tested live).
"""
import ast
import hashlib
import pathlib
import sys

import numpy as np

Q = 8380417
GAMMA1, GAMMA2, BETA, ETA = 1 << 19, (Q - 1) // 32, 196, 4
PROGRAM = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else \
    pathlib.Path(__file__).resolve().parents[2] / "mpc" / "Programs" / "Source" / "mldsa65_sign_attempt.mpc"


class FakeSint:
    """A vector of field elements mod q with the sint vector methods the code uses."""

    def __init__(self, values, size=None):
        if size is not None:  # sint(0, size=n)
            values = np.full(size, values, dtype=np.int64)
        self.v = np.asarray(values, dtype=np.int64) % Q

    def __len__(self):
        return len(self.v)

    def get_vector(self, base=0, size=None):
        size = len(self.v) - base if size is None else size
        return FakeSint(self.v[base:base + size])

    @staticmethod
    def concat(parts):
        return FakeSint(np.concatenate([p.v if isinstance(p, FakeSint) else np.asarray(p) for p in parts]))

    @staticmethod
    def zip(a, b):
        out = np.empty(2 * len(a), dtype=np.int64)
        out[0::2], out[1::2] = a.v, b.v
        return FakeSint(out)

    def _o(self, other):
        return other.v if isinstance(other, FakeSint) else other

    def __add__(self, o):
        return FakeSint(self.v + self._o(o))

    __radd__ = __add__

    def __sub__(self, o):
        return FakeSint(self.v - self._o(o))

    def __rsub__(self, o):
        return FakeSint(self._o(o) - self.v)

    def __mul__(self, o):
        return FakeSint((self.v * (self._o(o) % Q)) % Q)

    __rmul__ = __mul__


class FakeArray:
    def __init__(self, n):
        self.v = np.zeros(n, dtype=np.int64)

    def assign(self, values):
        self.v[:] = values

    def get_vector(self):
        return FakeSint(self.v)


class FakeCint:
    Array = FakeArray


def load(theta):
    """The program's module-level constants and functions, with THETA set, over FakeSint."""
    tree = ast.parse(PROGRAM.read_text())
    keep = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            keep.append(node)
        elif isinstance(node, ast.Assign) and all(isinstance(t, ast.Name) for t in node.targets):
            names = {t.id for t in node.targets}
            if names & {"Q", "N", "K", "L", "GAMMA1", "GAMMA2", "ETA", "BETA", "OMEGA", "ROUND_CONSTANTS",
                        "ROTATION_OFFSETS", "RATE_BITS", "KS", "PARITY11"}:
                keep.append(node)
        elif isinstance(node, ast.Assert) and "PARITY11" in ast.unparse(node):
            keep.append(node)
    ns = {"sint": FakeSint, "cint": FakeCint, "THETA": theta}
    exec(compile(ast.Module(body=keep, type_ignores=[]), str(PROGRAM), "exec"), ns)
    return ns


def bits_le(data):
    return [(byte >> i) & 1 for byte in data for i in range(8)]


def from_bits(bits):
    bits = [int(b) for b in bits]
    return bytes(sum(bits[8 * i + j] << j for j in range(8)) for i in range(len(bits) // 8))


def check_shake(ns, rng):
    shake = ns["shake256_bits"]
    for length in range(0, 301):
        msg = rng.bytes(length)
        out = shake([FakeSint(bits_le(msg))] if length else [[]], 8 * length, 384)
        assert from_bits(out.v) == hashlib.shake_256(msg).digest(48), f"SHAKE256 at {length} bytes"
    # the program's shape: mu (512 bits, secret) and w1Encode (6144 bits, secret)
    for _ in range(8):
        mu, w1 = rng.bytes(64), rng.bytes(768)
        out = shake([FakeSint(bits_le(mu)), FakeSint(bits_le(w1))], 512 + 6144, 384)
        assert from_bits(out.v) == hashlib.shake_256(mu + w1).digest(48), "SHAKE256 at the program's shape"
        # a public piece mixed in (the padding path takes public bit lists)
        out = shake([bits_le(mu), FakeSint(bits_le(w1))], 512 + 6144, 384)
        assert from_bits(out.v) == hashlib.shake_256(mu + w1).digest(48), "SHAKE256 with a public piece"


def centred(v):
    v = np.asarray(v) % Q
    return np.where(v > Q // 2, v - Q, v)


def fips_decompose(r):
    r = np.asarray(r) % Q
    r0 = r % (2 * GAMMA2)
    r0 = np.where(r0 > GAMMA2, r0 - 2 * GAMMA2, r0)
    wrap = (r - r0) == Q - 1
    return np.where(wrap, 0, (r - r0) // (2 * GAMMA2))


# The lines of phase a and keygen whose formulas main() re-evaluates: they are not functions,
# so they are pinned verbatim here, and a change to any of them fails this check.
PINNED = (
    "z_ok = less_than(part(bits, 0, L * N), 2 * (GAMMA1 - BETA) - 1)",
    "checked = concat([z + (GAMMA1 - BETA - 1), v, v2])",
    "v2 = v + ct0          # h = MakeHint(-c t0, w - c s2 + c t0)",
    "d = [xor(p, q) for p, q in zip(r1_v, r1_v2)]",
    "h = 1 - (1 - d[0]) * (1 - d[1]) * (1 - d[2]) * (1 - d[3])",
    "above_eight = nibble[3] * (1 - (1 - nibble[0]) * (1 - nibble[1]) * (1 - nibble[2]))",
    "coefficients = ETA - picked.get_vector()",
    "y = y + sint.get_random_bit(size=S * L * N) * (1 << j)",
    "y = y - (GAMMA1 - 1)",
)


def main():
    source = PROGRAM.read_text()
    missing = [line for line in PINNED if line not in source]
    assert not missing, f"the program no longer has these lines: {missing}"
    # every assignment to these names must be the pinned one (the batched path repeats them)
    lines = [ln.strip() for ln in source.splitlines()]
    for pinned in PINNED:
        for key in ("h = 1 - (1 - d[0])", "above_eight = ", "coefficients = ETA", "v2 = v + "):
            if not pinned.startswith(key):
                continue
            other = [ln for ln in lines if ln.startswith(key) and ln != pinned]
            assert not other, f"the program no longer has these lines: {other} differs from {pinned!r}"
    rng = np.random.default_rng(20261210)
    for theta in ("parity", "xor"):
        check_shake(load(theta), np.random.Generator(np.random.PCG64(rng.integers(1 << 62))))
        print(f"SHAKE256 (theta={theta}): the program's code matches hashlib at 0..300 bytes and its own shape")

    ns = load("parity")
    bits_of = lambda v, n=23: [FakeSint((np.asarray(v.v if isinstance(v, FakeSint) else v) % Q >> i) & 1)
                               for i in range(n)]
    compose = lambda bits: sum(np.asarray(b.v if isinstance(b, FakeSint) else b, dtype=np.int64) << i
                               for i, b in enumerate(bits))
    less_than = lambda bits, k: FakeSint((compose(bits) < k).astype(np.int64))

    # norm check, exhaustive over Z_q, in the program's form
    z = np.arange(Q, dtype=np.int64)
    ok = less_than(bits_of(FakeSint(z) + (GAMMA1 - BETA - 1)), 2 * (GAMMA1 - BETA) - 1).v.astype(bool)
    assert np.array_equal(ok, np.abs(centred(z)) < GAMMA1 - BETA), "norm check"
    print(f"norm check [||z|| < gamma1 - beta]: exact for all {Q:,} values of z")

    # MakeHint: h = 1 - prod(1 - (r1(v)_i xor r1(v2)_i)) equals [HighBits(v) != HighBits(v2)]
    ns["bit_decompose"], ns["less_than"] = bits_of, less_than
    xor = ns["xor"]
    r1a, r1b = np.meshgrid(np.arange(16), np.arange(16))
    da = [FakeSint((r1a.ravel() >> i) & 1) for i in range(4)]
    db = [FakeSint((r1b.ravel() >> i) & 1) for i in range(4)]
    d = [xor(p, q) for p, q in zip(da, db)]
    h = 1 - (1 - d[0]) * (1 - d[1]) * (1 - d[2]) * (1 - d[3])
    assert np.array_equal(h.v, (r1a.ravel() != r1b.ravel()).astype(np.int64)), "hint from r1 bits"
    decompose = ns["decompose_bits"] if "decompose_bits" in ns else None
    for _ in range(4):
        v = rng.integers(0, Q, 1 << 20)
        ct0 = rng.integers(-49 * (1 << 12), 49 * (1 << 12) + 1, 1 << 20)
        v2 = (v + ct0) % Q
        r1_v = decompose(bits_of(FakeSint(v)), low=False)[0]
        r1_v2 = decompose(bits_of(FakeSint(v2)), low=False)[0]
        d = [xor(p, q) for p, q in zip(r1_v, r1_v2)]
        h = 1 - (1 - d[0]) * (1 - d[1]) * (1 - d[2]) * (1 - d[3])
        # FIPS 204 MakeHint(z, r) = [HighBits(r) != HighBits(r + z)], with z = -c t0, r = v + c t0
        want = fips_decompose(v2) != fips_decompose(v2 - ct0)
        assert np.array_equal(h.v.astype(bool), want), "MakeHint"
    print("MakeHint: exact on all 256 pairs of r1 values and on 2^22 random (v, c t0) through decompose_bits")

    # nibble rejection (keygen) and the mask map (phase a), exhaustive
    n = np.arange(16)
    b = [FakeSint((n >> i) & 1) for i in range(4)]
    above_eight = b[3] * (1 - (1 - b[0]) * (1 - b[1]) * (1 - b[2]))
    assert np.array_equal(above_eight.v, (n >= 9).astype(np.int64)), "nibble rejection"
    assert sorted(ETA - n[n < 9]) == list(range(-ETA, ETA + 1)), "eta - nibble"
    y = np.arange(1 << 20) - (GAMMA1 - 1)
    assert y.min() == -GAMMA1 + 1 and y.max() == GAMMA1 and len(np.unique(y)) == 1 << 20, "mask range"
    print("nibble rejection and the mask map: exact (masks uniform on (-gamma1, gamma1], as FIPS 204)")


if __name__ == "__main__":
    main()
