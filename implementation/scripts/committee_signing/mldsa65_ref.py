"""Pure-Python ML-DSA-65 reference (FIPS 204) for the committee-signing prototype.

It serves two roles:
  * it computes the public inputs of the MPC program (the matrix A-hat in the
    NTT domain, t0, mu);
  * it is the test oracle for every stage of the MPC signing attempt.

It is checked against the Rust implementation (`committee_signing_reference`):
the same seed must give the same public key, and the same (seed, message, rnd)
the same signature, byte for byte (script_tests/test_committee_signing_reference.py).

Algorithm numbers refer to FIPS 204 (August 2024). Not constant time; research use only.
"""
import hashlib

Q = 8380417
N = 256
K = 6
L = 5
ETA = 4
TAU = 49
BETA = TAU * ETA  # 196
GAMMA1 = 1 << 19
GAMMA2 = (Q - 1) // 32  # 261,888
OMEGA = 55
D = 13
CTILDE_BYTES = 48  # lambda / 4 with lambda = 192
ZETA = 1753


def brv8(x):
    return int(f"{x:08b}"[::-1], 2)


ZETAS = [pow(ZETA, brv8(i), Q) for i in range(N)]


def shake256(data, n):
    return hashlib.shake_256(data).digest(n)


def shake128(data, n):
    return hashlib.shake_128(data).digest(n)


def mod_pm(r, alpha):
    """r mod+- alpha: the representative in (-alpha/2, alpha/2]."""
    r0 = r % alpha
    if r0 > alpha // 2:
        r0 -= alpha
    return r0


def centered(r):
    return mod_pm(r, Q)


def inf_norm(poly_vec):
    return max(abs(centered(c)) for poly in poly_vec for c in poly)


# --- NTT (Algorithms 41, 42) -------------------------------------------------

def ntt(poly):
    w = [c % Q for c in poly]
    m, length = 0, 128
    while length >= 1:
        start = 0
        while start < N:
            m += 1
            z = ZETAS[m]
            for j in range(start, start + length):
                t = z * w[j + length] % Q
                w[j + length] = (w[j] - t) % Q
                w[j] = (w[j] + t) % Q
            start += 2 * length
        length //= 2
    return w


def intt(w_hat):
    w = list(w_hat)
    m, length = N, 1
    while length < N:
        start = 0
        while start < N:
            m -= 1
            z = -ZETAS[m] % Q
            for j in range(start, start + length):
                t = w[j]
                w[j] = (t + w[j + length]) % Q
                w[j + length] = (t - w[j + length]) % Q
                w[j + length] = z * w[j + length] % Q
            start += 2 * length
        length *= 2
    f = 8347681  # 256^-1 mod q
    return [f * c % Q for c in w]


def pointwise(a, b):
    return [x * y % Q for x, y in zip(a, b)]


def poly_add(a, b):
    return [(x + y) % Q for x, y in zip(a, b)]


def poly_sub(a, b):
    return [(x - y) % Q for x, y in zip(a, b)]


def mat_vec(a_hat, vec):
    """INTT(A-hat o NTT(vec)) for vec in R_q^L."""
    vec_hat = [ntt(p) for p in vec]
    out = []
    for row in a_hat:
        acc = [0] * N
        for entry, v in zip(row, vec_hat):
            acc = poly_add(acc, pointwise(entry, v))
        out.append(intt(acc))
    return out


def poly_mul(c_hat, poly):
    return intt(pointwise(c_hat, ntt(poly)))


# --- sampling (Algorithms 29-34) ----------------------------------------------

def rej_ntt_poly(seed):
    out, n = [], 3 * 256 * 2
    stream = shake128(seed, n)
    pos = 0
    while len(out) < N:
        if pos + 3 > len(stream):
            n *= 2
            stream = shake128(seed, n)
        b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
        pos += 3
        z = ((b2 & 0x7F) << 16) | (b1 << 8) | b0
        if z < Q:
            out.append(z)
    return out


def expand_a(rho):
    return [[rej_ntt_poly(rho + bytes([s, r])) for s in range(L)] for r in range(K)]


def rej_bounded_poly(seed):
    out, n = [], 512
    stream = shake256(seed, n)
    pos = 0
    while len(out) < N:
        if pos >= len(stream):
            n *= 2
            stream = shake256(seed, n)
        z = stream[pos]
        pos += 1
        for b in (z & 0x0F, z >> 4):
            if b < 9 and len(out) < N:
                out.append((ETA - b) % Q)
    return out


def expand_s(rho_prime):
    s1 = [rej_bounded_poly(rho_prime + r.to_bytes(2, "little")) for r in range(L)]
    s2 = [rej_bounded_poly(rho_prime + (r + L).to_bytes(2, "little")) for r in range(K)]
    return s1, s2


def expand_mask(rho_pp, kappa):
    y = []
    for r in range(L):
        v = shake256(rho_pp + (kappa + r).to_bytes(2, "little"), 32 * 20)
        bits = int.from_bytes(v, "little")
        y.append([(GAMMA1 - ((bits >> (20 * i)) & 0xFFFFF)) % Q for i in range(N)])
    return y


def sample_in_ball(c_tilde):
    stream = shake256(c_tilde, 8 + 1024)
    signs = int.from_bytes(stream[:8], "little")
    pos = 8
    c = [0] * N
    for i in range(N - TAU, N):
        while True:
            j = stream[pos]
            pos += 1
            if j <= i:
                break
        c[i] = c[j]
        c[j] = (1 - 2 * ((signs >> (i + TAU - N)) & 1)) % Q
    return c


# --- rounding (Algorithms 35-40) ----------------------------------------------

def power2round(r):
    r_plus = r % Q
    r0 = mod_pm(r_plus, 1 << D)
    return (r_plus - r0) >> D, r0


def decompose(r):
    r_plus = r % Q
    r0 = mod_pm(r_plus, 2 * GAMMA2)
    if r_plus - r0 == Q - 1:
        return 0, r0 - 1
    return (r_plus - r0) // (2 * GAMMA2), r0


def high_bits(r):
    return decompose(r)[0]


def low_bits(r):
    return decompose(r)[1]


def make_hint(z, r):
    return high_bits(r) != high_bits(r + z)


def use_hint(h, r):
    m = (Q - 1) // (2 * GAMMA2)
    r1, r0 = decompose(r)
    if h and r0 > 0:
        return (r1 + 1) % m
    if h and r0 <= 0:
        return (r1 - 1) % m
    return r1


# --- encodings (Algorithms 16-28) ---------------------------------------------

def pk_encode(rho, t1):
    bits = 0
    for idx, c in enumerate(c for poly in t1 for c in poly):
        bits |= c << (10 * idx)
    return rho + bits.to_bytes(K * N * 10 // 8, "little")


def w1_encode(w1):
    out = bytearray()
    for poly in w1:
        for j in range(0, N, 2):
            out.append(poly[j] | (poly[j + 1] << 4))
    return bytes(out)


def hint_bit_pack(h):
    y = [0] * (OMEGA + K)
    index = 0
    for i in range(K):
        for j in range(N):
            if h[i][j]:
                y[index] = j
                index += 1
        y[OMEGA + i] = index
    return bytes(y)


def sig_encode(c_tilde, z, h):
    bits = 0
    for idx, c in enumerate(c for poly in z for c in poly):
        bits |= (GAMMA1 - centered(c)) << (20 * idx)
    return c_tilde + bits.to_bytes(L * N * 20 // 8, "little") + hint_bit_pack(h)


# --- key generation and signing (Algorithms 6, 7) -----------------------------

def keygen_from_seed(seed):
    expanded = shake256(seed + bytes([K, L]), 128)
    rho, rho_prime, k_seed = expanded[:32], expanded[32:96], expanded[96:]
    a_hat = expand_a(rho)
    s1, s2 = expand_s(rho_prime)
    t = [poly_add(p, s) for p, s in zip(mat_vec(a_hat, s1), s2)]
    t1 = [[power2round(c)[0] for c in poly] for poly in t]
    t0 = [[power2round(c)[1] % Q for c in poly] for poly in t]
    pk = pk_encode(rho, t1)
    tr = shake256(pk, 64)
    return {"rho": rho, "k_seed": k_seed, "tr": tr, "s1": s1, "s2": s2, "t0": t0,
            "t1": t1, "public_key": pk, "a_hat": a_hat}


def public_key_from_t(rho, t):
    """The public key, tr and t0 from rho and t = A s1 + s2 (keygen inside the MPC)."""
    polys = [t[N * i:N * (i + 1)] for i in range(K)]
    t1 = [[power2round(c)[0] for c in poly] for poly in polys]
    t0 = [[power2round(c)[1] % Q for c in poly] for poly in polys]
    pk = pk_encode(rho, t1)
    return {"rho": rho, "t1": t1, "t0": t0, "public_key": pk, "tr": shake256(pk, 64),
            "a_hat": expand_a(rho)}


def message_representative(tr, message):
    """mu for the pure ML-DSA external interface with an empty context."""
    return shake256(tr + b"\x00\x00" + message, 64)


def challenge_seed(mu, w1):
    return shake256(mu + w1_encode(w1), CTILDE_BYTES)


def attempt(key, mu, y):
    """One signing attempt from a given mask y (coefficients mod q).

    Returns a dict with the public c~, the accept decision, the signature
    parts on acceptance, and the internal values the MPC tests compare against.
    """
    w = mat_vec(key["a_hat"], y)
    w1 = [[high_bits(c) for c in poly] for poly in w]
    c_tilde = challenge_seed(mu, w1)
    c = sample_in_ball(c_tilde)
    c_hat = ntt(c)
    cs1 = [poly_mul(c_hat, p) for p in key["s1"]]
    cs2 = [poly_mul(c_hat, p) for p in key["s2"]]
    ct0 = [poly_mul(c_hat, p) for p in key["t0"]]
    z = [poly_add(a, b) for a, b in zip(y, cs1)]
    w_cs2 = [poly_sub(a, b) for a, b in zip(w, cs2)]
    r0 = [[low_bits(c) for c in poly] for poly in w_cs2]
    z_ok = inf_norm(z) < GAMMA1 - BETA
    r0_ok = max(abs(c) for poly in r0 for c in poly) < GAMMA2 - BETA
    h = [[make_hint((-a) % Q, (b + a) % Q) for a, b in zip(ct0_p, wc_p)]
         for ct0_p, wc_p in zip(ct0, w_cs2)]
    ct0_ok = inf_norm(ct0) < GAMMA2
    weight = sum(sum(row) for row in h)
    accept = z_ok and r0_ok and ct0_ok and weight <= OMEGA
    return {"w": w, "w1": w1, "c_tilde": c_tilde, "c": c, "z": z, "h": h,
            "accept": accept, "z_ok": z_ok, "r0_ok": r0_ok, "ct0_ok": ct0_ok,
            "hint_weight": weight}


def sign(key, message, rnd, max_attempts=1000):
    """Sign_internal with the hedged rnd (Algorithm 7). Returns (signature, kappa)."""
    mu = message_representative(key["tr"], message)
    rho_pp = shake256(key["k_seed"] + rnd + mu, 64)
    kappa = 0
    for _ in range(max_attempts):
        result = attempt(key, mu, expand_mask(rho_pp, kappa))
        if result["accept"]:
            return sig_encode(result["c_tilde"], result["z"], result["h"]), kappa
        kappa += L
    raise RuntimeError("no accepted attempt")


def verify(pk, message, sig):
    """Verify (Algorithm 8), for tests; the prototype also uses the Rust verifier."""
    rho, t1_bits = pk[:32], int.from_bytes(pk[32:], "little")
    t1 = [[(t1_bits >> (10 * (i * N + j))) & 0x3FF for j in range(N)] for i in range(K)]
    c_tilde = sig[:CTILDE_BYTES]
    z_bits = int.from_bytes(sig[CTILDE_BYTES:CTILDE_BYTES + L * N * 20 // 8], "little")
    z = [[(GAMMA1 - ((z_bits >> (20 * (i * N + j))) & 0xFFFFF)) % Q for j in range(N)] for i in range(L)]
    hb = sig[CTILDE_BYTES + L * N * 20 // 8:]
    h = [[False] * N for _ in range(K)]
    index = 0
    for i in range(K):
        end = hb[OMEGA + i]
        if end < index or end > OMEGA:
            return False
        for pos in range(index, end):
            h[i][hb[pos]] = True
        index = end
    if inf_norm(z) >= GAMMA1 - BETA:
        return False
    a_hat = expand_a(rho)
    tr = shake256(pk, 64)
    mu = message_representative(tr, message)
    c_hat = ntt(sample_in_ball(c_tilde))
    az = mat_vec(a_hat, z)
    ct1 = [poly_mul(c_hat, [(x << D) % Q for x in p]) for p in t1]
    w_approx = [poly_sub(a, b) for a, b in zip(az, ct1)]
    w1 = [[use_hint(hh, r) for hh, r in zip(hp, wp)] for hp, wp in zip(h, w_approx)]
    return challenge_seed(mu, w1) == c_tilde
