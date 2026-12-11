"""Custody trees over Z_q, for vectors: the Python twin of src/custody_tree.rs.

A secret vector is dealt down a mixed-arity tree; every node Shamir-shares its
value to its k children with a t-of-k majority gadget, t = floor(k/2) + 1, and
each leaf (one validator) holds one vector share. Leaves are numbered in mixed
radix, root digit first, so every subtree covers a contiguous range of leaves.

  deal             the dealing, one share vector per leaf
  replace_leaf     a validator replacement: the leaf's parent refreshes its sharing,
                   the new holder recovers its share from t siblings; only the k_L
                   leaves of that bottom gadget change
  composition      the coefficients Lambda_a of a minimal authorized set, so that
                   the root is sum_a Lambda_a * share_a; children holding a
                   `prefer` leaf are chosen first

Shares are stored as array("I") (4 bytes per element): the paper's (45,45,5)
tree holds 10,125 x 2,816 of them for an ML-DSA-65 key.

Research code: one process, no network, no verifiable dealing.
"""
import hashlib
import os
from array import array

Q = 8380417


_SEED = None
_COUNTER = 0


def seed(value):
    """Makes rand_vec a deterministic SHAKE256 stream (for reruns); None: os.urandom."""
    global _SEED, _COUNTER
    _SEED, _COUNTER = value, 0


def _random_bytes(n):
    global _COUNTER
    if _SEED is None:
        return os.urandom(n)
    _COUNTER += 1
    return hashlib.shake_256(b"custody.py/v1" + _SEED + _COUNTER.to_bytes(8, "little")).digest(n)


def rand_vec(n):
    """n uniform elements of Z_q (rejection-sampled 23-bit words)."""
    out = []
    while len(out) < n:
        need = n - len(out)
        buf = _random_bytes(3 * (need + need // 64 + 8))
        for i in range(0, len(buf) - 2, 3):
            x = (buf[i] | buf[i + 1] << 8 | buf[i + 2] << 16) & 0x7FFFFF
            if x < Q:
                out.append(x)
                if len(out) == n:
                    break
    return out


def inv(a):
    return pow(a % Q, Q - 2, Q)


def lagrange(points, at):
    out = []
    for i in points:
        num, den = 1, 1
        for j in points:
            if j != i:
                num = num * (at - j) % Q
                den = den * (i - j) % Q
        out.append(num * inv(den) % Q)
    return out


class Shape:
    def __init__(self, arities):
        arities = list(arities)
        if not arities or any(k < 3 for k in arities):
            raise ValueError("every level needs arity at least 3")
        self.arities = arities
        self.depth = len(arities)
        # leaves under one node of each level (level depth: a leaf)
        self.subtree = [1] * (self.depth + 1)
        for level in range(self.depth - 1, -1, -1):
            self.subtree[level] = self.subtree[level + 1] * arities[level]
        self.leaves = self.subtree[0]
        self.leaf_arity = arities[-1]

    def threshold(self, level):
        return self.arities[level] // 2 + 1

    def minimal_size(self):
        size = 1
        for level in range(self.depth):
            size *= self.threshold(level)
        return size

    def block(self, leaf):
        start = leaf - leaf % self.leaf_arity
        return range(start, start + self.leaf_arity)


def _eval(value, coeffs, x):
    """value + sum_k coeffs[k-1] x^k, coefficient-wise (Horner)."""
    if not coeffs:
        return list(value)
    acc = list(coeffs[-1])
    for c in reversed(coeffs[:-1]):
        acc = [(a * x + b) % Q for a, b in zip(acc, c)]
    return [(v + a * x) % Q for v, a in zip(value, acc)]


def deal(shape, secret):
    shares = [None] * shape.leaves

    def node(value, level, start):
        if level == shape.depth:
            shares[start] = array("I", value)
            return
        coeffs = [rand_vec(len(value)) for _ in range(shape.threshold(level) - 1)]
        for c in range(shape.arities[level]):
            node(_eval(value, coeffs, c + 1), level + 1, start + c * shape.subtree[level + 1])

    node(list(secret), 0, 0)
    return shares


def replace_leaf(shape, shares, leaf):
    """Replaces the holder of `leaf` in place. Returns (touched leaves, helpers)."""
    block = shape.block(leaf)
    t = shape.threshold(shape.depth - 1)
    width = len(shares[leaf])
    point = lambda b: b - block.start + 1  # noqa: E731
    # 1. refresh: each sibling adds g(x_b), with deg g = t - 1 and g(0) = 0
    refresh = [rand_vec(width) for _ in range(t - 1)]
    for b in block:
        if b != leaf:
            shares[b] = array("I", _eval(shares[b], refresh, point(b)))
    # 2. recovery from t siblings, each message masked; the masks sum to zero
    helpers = [b for b in block if b != leaf][:t]
    lambdas = lagrange([point(b) for b in helpers], point(leaf))
    masks = [rand_vec(width) for _ in range(t - 1)]
    masks.append([(-sum(col)) % Q for col in zip(*masks)] if masks else [0] * width)
    new = [0] * width
    for b, lam, m in zip(helpers, lambdas, masks):
        new = [(n + lam * s + x) % Q for n, s, x in zip(new, shares[b], m)]
    shares[leaf] = array("I", new)
    return list(block), helpers


def composition(shape, members, prefer=()):
    """[(leaf, Lambda_a)] for a minimal authorized subset of `members` (a set of
    leaves), or None if unauthorized. Children whose subtree holds a `prefer` leaf
    are chosen first."""
    prefer = set(prefer)

    def node(level, start):
        if level == shape.depth:
            return [(start, 1)] if start in members else None
        size = shape.subtree[level + 1]
        kids = list(range(shape.arities[level]))
        kids.sort(key=lambda c: not any(start + c * size <= p < start + (c + 1) * size for p in prefer))
        chosen = []
        for c in kids:
            below = node(level + 1, start + c * size)
            if below is not None:
                chosen.append((c + 1, below))
                if len(chosen) == shape.threshold(level):
                    break
        if len(chosen) < shape.threshold(level):
            return None
        lambdas = lagrange([x for x, _ in chosen], 0)
        return [(leaf, coeff * lam % Q) for (_, below), lam in zip(chosen, lambdas) for leaf, coeff in below]

    return node(0, 0)


def fingerprints(shares):
    """One digest per leaf, to measure which shares a step changed without a copy."""
    return [hashlib.blake2b(s.tobytes(), digest_size=16).digest() for s in shares]


def reconstruct(shares, coeffs):
    width = len(shares[coeffs[0][0]])
    out = [0] * width
    for leaf, lam in coeffs:
        out = [(o + lam * s) % Q for o, s in zip(out, shares[leaf])]
    return out


def reshare(dealings, coeffs, parties):
    """Each dealer a splits Lambda_a * share_a into `parties` additive sub-shares,
    one per committee member; member p's input is the sum of what it receives."""
    width = len(next(iter(dealings.values())))
    members = [[0] * width for _ in range(parties)]
    for leaf, lam in coeffs:
        value = [lam * s % Q for s in dealings[leaf]]
        running = value
        for p in range(parties - 1):
            sub = rand_vec(width)
            running = [(r - s) % Q for r, s in zip(running, sub)]
            members[p] = [(m + s) % Q for m, s in zip(members[p], sub)]
        members[-1] = [(m + r) % Q for m, r in zip(members[-1], running)]
    return members
