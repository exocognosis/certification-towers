"""Is MP-SPDZ's random-extraction matrix hyper-invertible over GF(2^8)?

Shamir<T>::get_hyper builds M[i][j] = prod_{k != j} U(n + i - k) * U(j - k)^-1 with the
differences taken in the integers and then cast to the field, U(x) = x mod 2^8 (two's
complement for negatives). Over Z_q that is the Lagrange basis; over GF(2^8) it is not.

For get_randoms(G, t), with n - t rows, privacy needs every (n - t) x (n - t) submatrix on the
columns of an honest set H (|H| = n - t) to be invertible. This checks that, exhaustively for
small n and on random honest sets otherwise, and also checks general square submatrices.
"""
import itertools, json, random, sys

POLY = 0x11B  # x^8 + x^4 + x^3 + x + 1, MP-SPDZ fields_2 entry {8, 4, 3, 1}


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x100:
            a ^= POLY
    return r


INV = [0] * 256
for a in range(1, 256):
    for b in range(1, 256):
        if mul(a, b) == 1:
            INV[a] = b
            break


def U(x):
    return x & 0xFF


def hyper(n, t):
    M = []
    for i in range(n - t):
        row = []
        for j in range(n):
            v = 1
            for k in range(n):
                if k != j:
                    d = U(j - k)
                    if d == 0:
                        raise ZeroDivisionError((j, k))
                    v = mul(mul(v, U(n + i - k)), INV[d])
            row.append(v)
        M.append(row)
    return M


def rank(rows):
    rows = [r[:] for r in rows]
    rk, cols = 0, len(rows[0]) if rows else 0
    for c in range(cols):
        piv = next((r for r in range(rk, len(rows)) if rows[r][c]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = INV[rows[rk][c]]
        rows[rk] = [mul(x, inv) for x in rows[rk]]
        for r in range(len(rows)):
            if r != rk and rows[r][c]:
                f = rows[r][c]
                rows[r] = [x ^ mul(f, y) for x, y in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def check(n, samples, rng):
    t = (n - 1) // 2
    M = hyper(n, t)
    m = n - t
    zero_entries = sum(v == 0 for row in M for v in row)
    combos = itertools.combinations(range(n), m) if samples is None else \
        (tuple(sorted(rng.sample(range(n), m))) for _ in range(samples))
    tested = bad = 0
    example = None
    for H in combos:
        tested += 1
        if rank([[row[j] for j in H] for row in M]) < m:
            bad += 1
            example = example or list(H)
    # general square submatrices (Lemma 1 style), random sizes
    gen_tested = gen_bad = 0
    for _ in range(samples or 2000):
        k = rng.randint(1, m)
        R = rng.sample(range(m), k)
        C = rng.sample(range(n), k)
        gen_tested += 1
        if rank([[M[i][j] for j in C] for i in R]) < k:
            gen_bad += 1
    return dict(n=n, t=t, rows=m, zero_entries=zero_entries, honest_sets_tested=tested,
                honest_sets_singular=bad, example_singular_honest_set=example,
                general_submatrices_tested=gen_tested, general_singular=gen_bad)


def hyper_fixed(n, t):
    """The same matrix with the differences taken in the field: U(n + i) - U(k), U(j) - U(k).
    Over Z_q (q > 2n) the entries are unchanged; over GF(2^8) it is the Lagrange basis on the
    nodes U(0..n-1) at the points U(n..2n-t-1), distinct when 2n - t <= 256."""
    M = []
    for i in range(n - t):
        row = []
        for j in range(n):
            v = 1
            for k in range(n):
                if k != j:
                    v = mul(mul(v, U(n + i) ^ U(k)), INV[U(j) ^ U(k)])
            row.append(v)
        M.append(row)
    return M


if __name__ == "__main__":
    rng = random.Random(1)
    out = []
    for n in [int(a) for a in sys.argv[1:]] or [3, 4, 5, 7, 9, 11, 15, 31, 63, 127, 255]:
        exhaustive = n <= 15
        r = check(n, None if exhaustive else 2000, rng)
        print(json.dumps(r), flush=True)
        out.append(r)
