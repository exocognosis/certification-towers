"""Reference model of the malicious-security check for the committee MPC.

The committee computes with degree-t Shamir sharings over Z_q, t < n/2, and the
semi-honest multiplication of the prototype. Against a malicious minority that
multiplication returns x y + e, with an additive error e that the adversary
chooses independently of the honest inputs (Genkin et al., STOC 2014). This
module models that setting and the check that catches such errors:

* openings with error detection: every share must lie on one degree-t
  polynomial, or the parties abort (Damgard-Nielsen, CRYPTO 2007);
* a distributed zero-knowledge check of all recorded products, by the
  compression of fully linear proofs (Boneh et al., CRYPTO 2019; Goyal, Song
  and Zhu, CRYPTO 2020), with its challenges in E = F_q[X]/(X^k - alpha),
  since q has only 23 bits.

The check: draw a random padding product (r, s, r s) in E; combine it (with
coefficient 1, so that it always counts) and all recorded products (with random
coefficients theta_j in E) into one inner-product claim <X, Y> = Z; then, per level, split the vectors into m parts, compute shares of
h(i) = <f(i), g(i)> for the degree-(m-1) interpolations f, g of the parts
(m - 1 of them come from the claim, the other m - 1 points from new products),
and replace the claim by f(rho), g(rho), h(rho) for a public random rho. The
last claim, a single product, is opened and checked. The padding keeps the
opened X and Y uniform, so a passing check reveals nothing; a false claim
survives with probability at most (1 + 2 (m - 1) levels) / (|E| - m).

The model also counts the rounds and the opened or multiplied elements, which
is the cost of an implementation inside MP-SPDZ.
"""
import hashlib
import random

Q = 8380417
K = 6
ALPHA = 7  # X^6 - 7 is irreducible over Z_q: 7 is neither a square nor a cube


class Abort(Exception):
    """An honest party detected cheating and stops."""


class Ext:
    """E = F_q[X]/(X^k - alpha); elements are tuples of k coefficients."""

    def __init__(self, q=Q, k=K, alpha=ALPHA):
        self.q, self.k, self.alpha = q, k, alpha
        self.zero = (0,) * k
        self.one = (1,) + (0,) * (k - 1)

    def lift(self, x):
        return (x % self.q,) + (0,) * (self.k - 1)

    def add(self, a, b):
        return tuple((x + y) % self.q for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % self.q for x, y in zip(a, b))

    def scale(self, a, c):
        """a times an element c of F_q."""
        return tuple(x * c % self.q for x in a)

    def mul(self, a, b):
        out = [0] * (2 * self.k - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        for i in range(2 * self.k - 2, self.k - 1, -1):  # X^k = alpha
            out[i - self.k] += self.alpha * out[i]
        return tuple(v % self.q for v in out[:self.k])

    def inv(self, a):
        return self.pow(a, self.q ** self.k - 2)

    def pow(self, a, e):
        r = self.one
        while e:
            if e & 1:
                r = self.mul(r, a)
            a, e = self.mul(a, a), e >> 1
        return r

    def from_bytes(self, data):
        """An element from uniform bytes, by rejection sampling of each coefficient below q."""
        mask, values = (1 << self.q.bit_length()) - 1, []
        for i in range(0, len(data) - 3, 4):
            v = int.from_bytes(data[i:i + 4], "little") & mask
            if v < self.q:
                values.append(v)
                if len(values) == self.k:
                    return tuple(values)
        raise ValueError("not enough bytes")


class Committee:
    """n parties holding degree-t Shamir sharings; parties in `corrupt` follow the adversary.

    A sharing is a list of n shares (party i holds the share at point i + 1).
    Shares may be F_q elements (ints) or E elements (tuples), coefficient-wise.
    """

    def __init__(self, n, t, field=None, corrupt=(), adversary=None, seed=0):
        assert 2 * t < n
        self.n, self.t, self.E = n, t, field or Ext()
        self.q = self.E.q
        self.corrupt = set(corrupt)
        self.adversary = adversary or Adversary()
        self.rng = random.Random(seed)
        self.recorded = []  # (x, y, z) sharings of F_q values since the last check
        self.rounds = 0
        self.cost = {"mul": 0, "dot": 0, "open": 0, "coin": 0}
        self.lagrange = self._lagrange_at_zero(range(1, t + 2))

    # --- sharings ---------------------------------------------------------------

    def _lagrange_at_zero(self, points):
        points = list(points)
        out = []
        for i in points:
            num = den = 1
            for j in points:
                if j != i:
                    num, den = num * (-j) % self.q, den * (i - j) % self.q
            out.append(num * pow(den, self.q - 2, self.q) % self.q)
        return out

    def share(self, secret):
        if isinstance(secret, tuple):
            columns = [self.share(c) for c in secret]
            return [tuple(col[i] for col in columns) for i in range(self.n)]
        coeffs = [secret % self.q] + [self.rng.randrange(self.q) for _ in range(self.t)]
        return [sum(c * pow(x, e, self.q) for e, c in enumerate(coeffs)) % self.q
                for x in range(1, self.n + 1)]

    def value(self, sharing):
        """The secret defined by the honest parties' shares (for the model only)."""
        honest = [i for i in range(self.n) if i not in self.corrupt][:self.t + 1]
        lag = self._lagrange_at_zero([i + 1 for i in honest])
        if isinstance(sharing[0], tuple):
            return tuple(sum(l * sharing[i][c] for l, i in zip(lag, honest)) % self.q
                         for c in range(self.E.k))
        return sum(l * sharing[i] for l, i in zip(lag, honest)) % self.q

    def lin(self, terms, const=None):
        """Local linear combination: sum of c * sharing, for F_q or E sharings."""
        out = None
        for c, sh in terms:
            if isinstance(sh[0], tuple):
                part = [self.E.mul(c, s) if isinstance(c, tuple) else self.E.scale(s, c) for s in sh]
                out = part if out is None else [self.E.add(a, b) for a, b in zip(out, part)]
            elif isinstance(c, tuple):
                part = [self.E.scale(c, s) for s in sh]
                out = part if out is None else [self.E.add(a, b) for a, b in zip(out, part)]
            else:
                part = [c * s % self.q for s in sh]
                out = part if out is None else [(a + b) % self.q for a, b in zip(out, part)]
        return out

    # --- the protocol's operations ----------------------------------------------

    def open(self, sharing, label="open"):
        """Opening with error detection: all n shares must lie on one degree-t polynomial."""
        self.cost["open"] += 1
        sent = [self.adversary.opening(self, label, i, s) if i in self.corrupt else s
                for i, s in enumerate(sharing)]
        is_ext = isinstance(sent[0], tuple)
        columns = [[s[c] for s in sent] for c in range(self.E.k)] if is_ext else [sent]
        values = []
        for col in columns:
            secret = sum(l * col[i] for i, l in enumerate(self.lagrange)) % self.q
            poly_at = self._interpolator(col[:self.t + 1])
            if any(poly_at(x) != col[x - 1] for x in range(self.t + 2, self.n + 1)):
                raise Abort(f"inconsistent sharing in {label}")
            values.append(secret)
        return tuple(values) if is_ext else values[0]

    def _interpolator(self, ys):
        xs = list(range(1, len(ys) + 1))

        def at(x):
            total = 0
            for i, (xi, yi) in enumerate(zip(xs, ys)):
                num = den = 1
                for j, xj in enumerate(xs):
                    if j != i:
                        num, den = num * (x - xj) % self.q, den * (xi - xj) % self.q
                total += yi * num * pow(den, self.q - 2, self.q)
            return total % self.q
        return at

    def random(self, ext=False):
        """A random sharing (in the protocol, from hyper-invertible extraction)."""
        if ext:
            return self.share(tuple(self.rng.randrange(self.q) for _ in range(self.E.k)))
        return self.share(self.rng.randrange(self.q))

    def coin(self):
        """A public random element of E: a random sharing, opened with error detection."""
        self.cost["coin"] += 1
        return self.open(self.random(ext=True), "coin")

    def mul(self, x, y, label="mul", record=True):
        """Semi-honest multiplication of F_q sharings: x y + e, e from the adversary."""
        self.cost["mul"] += 1
        err = self.adversary.error(self, label) if self.corrupt else 0
        z = self.share((self.value(x) * self.value(y) + err) % self.q)
        if record:
            self.recorded.append((x, y, z))
        return z

    def dot(self, xs, ys, label="dot"):
        """Inner product of E-sharing vectors, by one degree reduction per coefficient.

        Coefficient c of sum_j xs_j ys_j is a sum of products of F_q coefficient
        sharings, so it costs k semi-honest inner products (k^2 local products).
        """
        self.cost["dot"] += self.E.k
        total = self.E.zero
        for a, b in zip(xs, ys):
            total = self.E.add(total, self.E.mul(self.value(a), self.value(b)))
        if self.corrupt:
            total = self.E.add(total, self.adversary.ext_error(self, label))
        return self.share(total)

    # --- the check ----------------------------------------------------------------

    def verify(self, m=2):
        """Check every recorded product since the last check; abort on failure."""
        E, tuples = self.E, self.recorded
        self.recorded = []
        r, s = self.random(ext=True), self.random(ext=True)
        rs = self.dot([r], [s], "padding")
        self.rounds += 1
        theta = [E.one] + self._coefficients(len(tuples))
        self.rounds += 1
        X = [self.lin([(theta[0], r)])] + [self.lin([(th, x)]) for th, (x, _, _) in zip(theta[1:], tuples)]
        Y = [s] + [self.lin([(E.one, y)]) for _, y, _ in tuples]
        Z = self.lin([(theta[0], rs)] + [(th, z) for th, (_, _, z) in zip(theta[1:], tuples)])
        levels = 0
        while len(X) > 1:
            X, Y, Z = self._compress(X, Y, Z, m)
            levels += 1
        x, y, z = self.open(X[0], "final x"), self.open(Y[0], "final y"), self.open(Z, "final z")
        self.rounds += 1
        if E.mul(x, y) != z:
            raise Abort("product check failed")
        return {"tuples": len(tuples), "levels": levels, "opened": (x, y, z)}

    def _coefficients(self, count):
        """count coefficients in E, expanded from one coin."""
        seed = repr(self.coin()).encode()
        out = []
        for j in range(count):
            out.append(self.E.from_bytes(hashlib.shake_256(seed + j.to_bytes(8, "little")).digest(256)))
        return out

    def _compress(self, X, Y, Z, m):
        E = self.E
        pad = -len(X) % m
        zero = self.share(E.zero)
        X, Y = X + [zero] * pad, Y + [zero] * pad
        size = len(X) // m
        parts_x = [X[i * size:(i + 1) * size] for i in range(m)]
        parts_y = [Y[i * size:(i + 1) * size] for i in range(m)]
        # h(i) for i = 1 .. m - 1 directly, h(m) from the claim, h(m+1 .. 2m-1) from
        # the interpolations; all 2m - 2 inner products take one round together.
        h = [self.dot(parts_x[i], parts_y[i], f"h{i + 1}") for i in range(m - 1)]
        h.append(self.lin([(E.one, Z)] + [(self.q - 1, hi) for hi in h]))
        for point in range(m + 1, 2 * m):
            fx = self._interpolate(parts_x, point)
            gy = self._interpolate(parts_y, point)
            h.append(self.dot(fx, gy, f"h{point}"))
        self.rounds += 1
        while True:
            rho = self.coin()
            if all(rho != E.lift(i) for i in range(1, m + 1)):
                break
        self.rounds += 1
        new_x = self._interpolate(parts_x, rho)
        new_y = self._interpolate(parts_y, rho)
        new_z = self.lin([(c, hi) for c, hi in zip(self._basis(2 * m - 1, rho), h)])
        return new_x, new_y, new_z

    def _basis(self, count, point):
        """Lagrange basis on 1..count, evaluated at point (an int or an element of E)."""
        E = self.E
        p = point if isinstance(point, tuple) else E.lift(point)
        out = []
        for i in range(1, count + 1):
            num, den = E.one, 1
            for j in range(1, count + 1):
                if j != i:
                    num = E.mul(num, E.sub(p, E.lift(j)))
                    den = den * (i - j) % self.q
            out.append(E.scale(num, pow(den, self.q - 2, self.q)))
        return out

    def _interpolate(self, parts, point):
        """The degree-(m-1) vector polynomial through parts at 1..m, evaluated at point."""
        basis = self._basis(len(parts), point)
        return [self.lin([(b, part[j]) for b, part in zip(basis, parts)])
                for j in range(len(parts[0]))]


class Adversary:
    """Honest behaviour; subclass to deviate."""

    def error(self, committee, label):
        return 0

    def ext_error(self, committee, label):
        return committee.E.zero

    def opening(self, committee, label, party, share):
        return share


def cost_model(products, m=2, k=K, q=Q):
    """Rounds and traffic of one check over `products` recorded products.

    Per level: 2m - 2 inner products in E (k semi-honest inner products each,
    one degree reduction apiece) in one round, then one coin. The padding
    product, the theta coin and the final opening take one round each.
    """
    levels, size = 0, products + 1
    while size > 1:
        size = -(-size // m)
        levels += 1
    return {
        "levels": levels,
        "rounds": 3 + 2 * levels,
        "inner_products": k * (1 + levels * (2 * m - 2)),
        "coins": 1 + levels,
        "final_openings": 3 * k,
        "miss_bound": (1 + 2 * (m - 1) * levels) / (q ** k - m),
    }
