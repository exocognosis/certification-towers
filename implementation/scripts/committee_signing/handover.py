"""Dealers and the handover key check for the committee-signing prototype.

A set of dealers holds a t-of-D Shamir sharing of the key (s1, s2) over Z_q. A
designated minimal set of t dealers reshares to the committee: each dealer
splits its value into n additive sub-shares, one per member, and each member
combines what it receives with the public Lagrange coefficients. The committee
then holds an additive sharing of s' = sum_a lambda_a * dealing_a, which the MPC
phase `handover` checks against the public t = t1 * 2^d + t0.

A corrupt dealer that deals value + e shifts the key by Delta = lambda_a * e.
The scenarios below choose Delta at the key level and derive e from it:

  honest      Delta = 0; the check must accept.
  offset      Delta uniform; the residual is A Delta1 + Delta2, nonzero.
  shift       Delta = (0, delta * unit), the shift that a check with a secret
              t0 could not detect. The residual is delta * unit whatever s2 is.
  consistent  Delta = (unit, -A unit), which satisfies the linear relation; the
              residual is zero and the range check must reject.

The dealer model is a simulation of the handover's arithmetic. Real dealers
would Shamir-share to the members directly; MP-SPDZ's input step stands in for
that here.
"""
import secrets

import mldsa65_ref as R

KEY_LEN = (R.L + R.K) * R.N
SCENARIOS = ("honest", "offset", "shift", "consistent")


def inv(a):
    return pow(a % R.Q, R.Q - 2, R.Q)


def lagrange_at_zero(points):
    lambdas = []
    for i in points:
        num, den = 1, 1
        for j in points:
            if j != i:
                num = num * (-j) % R.Q
                den = den * (i - j) % R.Q
        lambdas.append(num * inv(den) % R.Q)
    return lambdas


def shamir_share(vector, dealers, threshold):
    """Shares at points 1..dealers of a degree threshold-1 sharing of each coefficient."""
    coeffs = [[secrets.randbelow(R.Q) for _ in vector] for _ in range(threshold - 1)]
    shares = {}
    for x in range(1, dealers + 1):
        powers = [pow(x, k, R.Q) for k in range(1, threshold)]
        shares[x] = [(v + sum(c[i] * pk for c, pk in zip(coeffs, powers))) % R.Q
                     for i, v in enumerate(vector)]
    return shares


def reconstruct(dealings, points, lambdas):
    return [sum(lam * dealings[x][i] for x, lam in zip(points, lambdas)) % R.Q
            for i in range(len(dealings[points[0]]))]


def reshare(dealings, points, lambdas, parties):
    """Each dealer splits its dealing additively; member i combines with the lambdas."""
    members = [[0] * KEY_LEN for _ in range(parties)]
    for x, lam in zip(points, lambdas):
        value = dealings[x]
        running = list(value)
        for p in range(parties - 1):
            sub = [secrets.randbelow(R.Q) for _ in range(KEY_LEN)]
            running = [(r - s) % R.Q for r, s in zip(running, sub)]
            members[p] = [(m + lam * s) % R.Q for m, s in zip(members[p], sub)]
        members[-1] = [(m + lam * r) % R.Q for m, r in zip(members[-1], running)]
    return members


def split(vector):
    s1 = [vector[R.N * i:R.N * (i + 1)] for i in range(R.L)]
    s2 = [vector[R.L * R.N + R.N * i:R.L * R.N + R.N * (i + 1)] for i in range(R.K)]
    return s1, s2


def a_times(a_hat, polys):
    return R.mat_vec(a_hat, [[c % R.Q for c in p] for p in polys])


def deviation(scenario, a_hat):
    """The key-level deviation Delta = (Delta1, Delta2) of a scenario, flattened."""
    if scenario == "honest":
        return [0] * KEY_LEN
    if scenario == "offset":
        return [secrets.randbelow(R.Q) for _ in range(KEY_LEN)]
    unit = [1] + [0] * (R.N - 1)
    zero = [0] * R.N
    if scenario == "shift":
        return [0] * (R.L * R.N) + unit + [0] * ((R.K - 1) * R.N)
    if scenario == "consistent":
        d1 = [unit] + [zero] * (R.L - 1)
        d2 = [[(-c) % R.Q for c in p] for p in a_times(a_hat, d1)]
        return [c for p in d1 + d2 for c in p]
    raise ValueError(scenario)


def predicted_residual(a_hat, delta):
    """A Delta1 + Delta2: what the committee opens, computed from Delta alone."""
    d1, d2 = split(delta)
    return [(a + b) % R.Q for pa, pb in zip(a_times(a_hat, d1), d2) for a, b in zip(pa, pb)]


def in_range(vector):
    return all(abs(R.centered(v)) <= R.ETA for v in vector)


def public_t(key):
    return [(t1 * (1 << R.D) + t0) % R.Q for p1, p0 in zip(key["t1"], key["t0"])
            for t1, t0 in zip(p1, p0)]


def superseded_check_accepts(key, delta):
    """Test oracle: the outcome of a check that deals t0 as a secret.

    That check tests A s1' + s2' - t0' = t1 * 2^d and the ranges of s1', s2'
    and t0'. A shift of s2 and t0 by a common delta passes the linear test, so
    its outcome is decided by the ranges, which depend on the secret s2.
    """
    d1, d2 = split(delta)
    assert all(c == 0 for p in d1 for c in p), "defined for shifts only"
    s2 = [[(c + d) % R.Q for c, d in zip(p, dp)] for p, dp in zip(key["s2"], d2)]
    t0 = [[(c + d) % R.Q for c, d in zip(p, dp)] for p, dp in zip(key["t0"], d2)]
    half = 1 << (R.D - 1)
    return (in_range([c for p in s2 for c in p])
            and all(-half < R.centered(c) <= half for p in t0 for c in p))
