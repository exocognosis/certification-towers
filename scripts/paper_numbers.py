#!/usr/bin/env python3
"""Every number in the self-similar certification paper, from exact arithmetic.

Run:  python3 -I numbers.py            (prints all tables)
      python3 -I paper_numbers.py --tex      (also writes ../paper/numbers.tex macros)

No sampling or simulation. Inputs that come from measurements are listed in
MEASURED with their source.
"""
from fractions import Fraction
from math import comb, log2, ceil, floor, exp
import sys, os

# ---------------------------------------------------------------- constants
SIG = {"ML-DSA-44": 2420, "ML-DSA-65": 3309, "ML-DSA-87": 4627}   # FIPS 204
PK = {"ML-DSA-44": 1312, "ML-DSA-65": 1952, "ML-DSA-87": 2592}
FRAMING = 40          # bytes per commit entry besides the signature (flag, address, timestamp)
CERT_V1 = 3443        # LNCS rev4 Sec. 9: certificate with 16-byte chain id
ROOT = 32             # vote-root / witness-root field added in certificate v2
CERT_V2 = CERT_V1 + ROOT
BLOCK_S = 6           # seconds per block
YEAR_BLOCKS = 365 * 24 * 3600 // BLOCK_S      # 5,256,000
W_DAYS = 21           # retention window (a typical unbonding period)
W_BLOCKS = W_DAYS * 24 * 3600 // BLOCK_S      # 302,400
EPOCH_BLOCKS = 600    # one-hour epochs
ROTATION = SIG["ML-DSA-65"] + PK["ML-DSA-65"] + 32 + 16 + 1 + 16 + 32  # sig + new key + fields

GAMMA1, GAMMA2, BETA, L, K_ = 2**19, (8380417 - 1) // 32, 196, 5, 6
P_Z = Fraction(2 * (GAMMA1 - BETA) - 1, 2 * GAMMA1) ** (256 * L)
P_LOW = exp(-256 * K_ * BETA / GAMMA2)

MEASURED = {
    # Desktop committee run of 2026-10-20 (Sec. speed): coordinator binding on,
    # MP-SPDZ 6a2256e with the GCC fix, one 64-thread host, loopback TCP, audit mode,
    # malicious-with-abort ATLAS; median of 3 runs per size (rounds and MB were
    # identical across the 3). See desktop_night.py.
    "MA_rounds": {63: 2822, 95: 2982, 127: 3142, 191: 3462, 255: 3780},
    "MA_MB": {63: 72.35, 95: 73.64, 127: 74.93, 191: 77.90, 255: 81.17},
    # Linear fits over n = 63..255 (desktop_night.py, max residual 0.8 rounds, 0.25 MB):
    # phase a = 2237.9 + 4.991 n rounds, phase b = 270 rounds (constant in n);
    # MB per party per attempt = 69.25 + 0.0460 n. Used only for the projected row.
    "MA_rounds_fit": (2237.9 + 270.0, 4.991),
    "MA_MB_fit": (69.25, 0.0460),
    # Per-round cost over loopback netem at 50 ms one-way delay, n = 3 and 15, toy
    # multiplication chain: 1.01-1.19 x delay over the four configurations.
    "round_cost_at_50ms": (1.01, 1.19),
    # Every committee attempt with a logged accept bit, random mode, 2026-10-01 to 11-03,
    # semi-honest and malicious-with-abort pooled (both run the same rejection sampling);
    # deduplicated by c~. Tabulated by the E6 run tables (normalize_runs.py, attempts.csv).
    # Replaces 0.191 over 225 attempts, whose per-attempt records were not located.
    "accept_rate": 66 / 390,
    "accept_count": (66, 390),   # accepted / total attempts
    # End-to-end rehearsal on one Mac (16 GB), 2026-11-08/09: the full member-served protocol
    # (dealerless keygen, certificate v2, malicious-with-abort, n = 15 over 4 members with seats
    # 5/4/3/3), 24 consecutive certificates per run, harness latagg-gate scripts/gate/rehearsal.py
    # (3a1b53f for S=1, 5dccbe9 for S=4). Reduced by rehearsal_numbers.py.
    #   S=1, no delay: 24 certs / 104 attempts, 49.8 s per attempt.
    #   S=1, 50 ms one-way loopback delay: 24 / 111, 230.9 s per attempt, p50 932 s, p95 2339 s.
    #   Rounds per attempt from the run's own logs: phase a 2289-2307 + phase b 253-266.
    #   Delay cost: 181.2 s per attempt over 2542-2573 rounds at 50 ms -> 1.41-1.43 delta/round
    #   (includes any per-attempt setup that scales with delay).
    #   S=4, 50 ms: 48 batches, 452 s per batch, p50 450 s, p95 1913 s; confounded by swap
    #   (S=4 compile ~35 GB on 16 GB), so not used for the round cost.
    #   Hetzner fleet gate24, 2026-11-11 (latagg-gate 10a7556 + configure fix 90afe1b): same
    #   protocol and n, S=4, 2 hosts: fsn1 ccx33 (coordinator + members 0,2,3) and ash cpx41
    #   (member 1, shared vCPU, swapping during keygen); real transatlantic 49.7 ms one-way.
    #   24/24 consecutive, 90 attempts / 35 batches, 334.9 s per batch, p50 288.5 s,
    #   p95 947.2 s, max 1584.3 s, keygen 3175 s; 3 requests retried automatically (019:
    #   port 32798 already in use; 020-021: peer timeout). Harness conditions all true, but NOT
    #   the MVP-PLAN step-5 gate: 15 seats (not the D1 count) on 2 hosts (not >= 3).
    #   Hetzner fleet gate63, 2026-11-12 (latagg-gate d44a4f4): the Towers devnet gate. n = 63 over
    #   16 validators (powers 12,8,6,5,4,4,3,3,3,3,2,2,2,2,2,2 = seats), S=4, same 2 hosts (34 / 29
    #   seats), 2 h epoch (P2-R43). 24/24 consecutive, 0 retries, 132 attempts / 44 batches,
    #   764 s per batch, acceptance 0.182, p50 771.5 s, p95 3022.3 s (<= 3600), max 3295.4 s,
    #   keygen 666 s; 6 of 24 over 1800 s (a 1 h epoch fails). 2 hosts accepted under D5 (P2-R44).
    "rehearsal": {
        "n": 15, "certs": 24,
        "rounds": (2289 + 253, 2307 + 266),
        "extra_s_per_attempt_50ms": 181.2,
        "accept_count": (48, 215),          # S=1 runs pooled (no-delay + 50 ms)
        "s1_50ms_p50_p95": (932, 2339),
        "s4_50ms_p50_p95": (450, 1913),
        "s4_50ms_s_per_batch": 452,
        "fleet_s4_50ms_p50_p95": (288.5, 947.2),
        "fleet_s4_50ms_s_per_batch": 334.9,
        "fleet_s4_retried": 3,
        "gate63_p50_p95_max": (771.5, 3022.3, 3295.4),
        "gate63_s_per_batch": 764.1,
        "gate63_accept_count": (24, 132),
        "gate63_over_1800": 6,
    },
}
PROJECTED_N = 1447               # honest-majority sampled committee at 2^-128 (lem:sampled)


def lg(x):
    """log2 of a positive Fraction or int, exact inputs."""
    x = Fraction(x)
    return log2(x.numerator) - log2(x.denominator)


# ------------------------------------------------- committee trust-model failure
def binom_tail(c, f, m):
    """Pr[Bin(c, f) >= m] exactly, f a Fraction."""
    return sum(Fraction(comb(c, j)) * f**j * (1 - f) ** (c - j) for j in range(m, c + 1))


def hyper_tail(N, F, c, m):
    """Pr[Hypergeometric(N, F, c) >= m] exactly."""
    return Fraction(sum(comb(F, j) * comb(N - F, c - j) for j in range(m, min(F, c) + 1)), comb(N, c))


def committee_table():
    rows = []
    f = Fraction(1, 3)
    for c in (63, 127, 255, 511, 1023, 1447, 1701):
        m = (c + 1) // 2           # corrupt members needed to break honest majority (c odd)
        rows.append((c, -lg(binom_tail(c, f, m))))
    return rows


def committee_hyper(N=10125):
    F = ceil(N / 3) - 1
    out = []
    for c in (63, 255, 1447):
        out.append((c, -lg(hyper_tail(N, F, c, (c + 1) // 2))))
    return F, out


# ------------------------------------------------------- seat apportionment
def apportion_min_seats(f, n_corrupt):
    """Smallest S with f*S + n_corrupt < S/2 (Lean: Apportion.corrupt_seats_lt_half)."""
    S = 1
    while not (f * S + n_corrupt < Fraction(S, 2)):
        S += 1
    return S


# ------------------------------------------------------------------ storage
def commit_bytes(N, scheme, s=Fraction(1)):
    return s * N * (SIG[scheme] + FRAMING)


def permanent_per_block(K):
    return Fraction(CERT_V2, K) + Fraction(ROTATION, EPOCH_BLOCKS)


def storage_table():
    rows = []
    for N in (100, 180, 1000, 10000):
        for scheme in ("ML-DSA-65", "ML-DSA-87"):
            C = commit_bytes(N, scheme)
            for K in (1, 100, 600):
                P = permanent_per_block(K)
                rows.append((N, scheme, K, float(C), float(P), float(C / P),
                             float(C * YEAR_BLOCKS) / 1e12, float(P * YEAR_BLOCKS) / 1e6,
                             float(C * W_BLOCKS) / 1e9))
    return rows


def witness_table():
    rows = []
    for payload in (150, 250, 500, 1000):
        for with_pk in (False, True):
            wit = SIG["ML-DSA-65"] + (PK["ML-DSA-65"] if with_pk else 0)
            before = payload + wit
            after = payload  # per-block witness root amortized below 1 byte/tx at >=32 tx/block
            rows.append((payload, with_pk, before, after, before / after))
    return rows


# -------------------------------------------------------------------- speed
def iterations(p, S):
    """Expected rounds of S parallel attempts until one accepts."""
    return 1 / (1 - (1 - p) ** S)


def speed_table():
    p = MEASURED["accept_rate"]
    rows = []
    a, b = MEASURED["MA_rounds_fit"]
    am, bm = MEASURED["MA_MB_fit"]
    rounds = dict(MEASURED["MA_rounds"])
    rounds[PROJECTED_N] = a + b * PROJECTED_N
    mbs = dict(MEASURED["MA_MB"])
    mbs[PROJECTED_N] = am + bm * PROJECTED_N
    for n, R in rounds.items():
        for S in (1, 8):
            it = iterations(p, S)
            for delta_ms in (10, 50, 100):
                t = it * R * delta_ms / 1000.0
                mb = it * S * mbs[n]
                rows.append((n, S, delta_ms, it, t, mb))
    return rows


def das_samples(k, lam=128):
    """2D Reed-Solomon (Al-Bassam et al.): a k x k share matrix extended to 2k x 2k is
    unrecoverable only if at least (k+1)^2 shares are withheld. A uniform sample then
    misses every withheld share with probability at most 1 - (k+1)^2/(2k)^2; the
    smallest s with that miss probability^s < 2^-lam."""
    miss = 1 - Fraction((k + 1) ** 2, (2 * k) ** 2)
    s = 1
    while miss ** s >= Fraction(1, 2 ** lam):
        s += 1
    return s, miss


def das_table(share=512, digest=32):
    """Per-node bytes per block to sample a block's commit (ML-DSA-65) at 2^-128.

    Layout: each validator's entry (signature plus framing, absent markers padded to the
    same size) occupies e = ceil(entry/share) adjacent shares of one row, so a row holds
    floor(k/e) entries and k is the smallest size with k*floor(k/e) >= N. The code has
    length 2k, so it needs a field with at least 2k points (GF(2^16), or F_q itself).
    A sampling node downloads the 2*2k row and column roots once per block and checks
    them against the availability root; each sample is then a share plus a Merkle path of
    ceil(log2 2k) digests in its row."""
    entry = SIG["ML-DSA-65"] + FRAMING
    e = -(-entry // share)
    rows = []
    for N in (180, 10000):
        k = e
        while k * (k // e) < N:
            k += 1
        s, miss = das_samples(k)
        path = digest * (2 * k - 1).bit_length()        # ceil(log2 2k) digests
        roots = 2 * (2 * k) * digest
        per_node = s * (share + path) + roots
        data = commit_bytes(N, "ML-DSA-65")
        opening = e * share + digest * (2 * (2 * k - 1).bit_length() + (4 * k - 1).bit_length())
        fraud = k * (share + path)                        # k shares of one row, with paths
        rows.append((N, float(data), k, s, float(miss), per_node, e, opening, fraud))
    return rows


# ML-DSA-65 verification cost (FIPS 204 Alg. 8), counted for an in-circuit verifier
SHAKE128_RATE, SHAKE256_RATE = 168, 136


def perms(nbytes, rate):
    """Keccak-f[1600] permutations to absorb nbytes (with padding) or squeeze them."""
    return -(-(nbytes + 1) // rate)


def mldsa_verify_cost(msg_bytes=128):
    """msg_bytes: the signed message; a vote or certificate message of up to about
    200 bytes makes mu = H(tr || 0 || 0 || M) two permutations."""
    k, l, d = 6, 5, 256
    rej_bytes = -(-3 * 256 * (1 << 23) // 8380417)        # expected bytes per RejNTTPoly
    per_key_perm = k * l * -(-rej_bytes // SHAKE128_RATE) + perms(1952, SHAKE256_RATE)
    per_sig_perm = perms(64 + 2 + msg_bytes, SHAKE256_RATE) + perms(64 + 768, SHAKE256_RATE) + 1
    ntt = d // 2 * 8                                       # butterflies per NTT
    ntts = l + 1 + k                                       # z, c forward; result inverse
    mults = ntts * ntt + k * l * d + k * d                 # butterflies + A z + c t1 2^d
    return {"per_key_perm": per_key_perm, "per_key_ntt": k, "per_sig_perm": per_sig_perm,
            "per_sig_ntts": ntts, "per_sig_mults": mults, "per_sig_usehint": k * d}


def preprocessing_floor(delta_ms=50, S=8):
    """Online rounds once mask work and HighBits(Ay) are precomputed: the sponge over
    mu || w1Encode(w1) (24 rounds of AND-depth per permutation, sequential absorption)
    plus phase b of a malicious-with-abort attempt (270 rounds, measured)."""
    sponge = 24 * perms(64 + 768, SHAKE256_RATE)
    rounds = sponge + 270
    it = iterations(MEASURED["accept_rate"], S)
    return sponge, rounds, rounds * delta_ms / 1000, it * rounds * delta_ms / 1000


def bandwidth_at_cadence(mb_per_sig, K):
    return mb_per_sig * 8 / (K * BLOCK_S)       # Mbit/s


# ---------------------------------------------------------------- key setup
KEYGEN_CANDIDATES = 5800         # half-bytes drawn by phase keygen (mldsa65_sign_attempt.mpc)
KEYGEN_NEED = (5 + 6) * 256      # coefficients of (s1, s2) for ML-DSA-65
KAPPA_DEFAULT = 40               # run_committee_signing.py --max-attempts default (9d1287a, 60f293c)
KEYSETUP_RUN_CAP = 2**8         # cap R on key-setup runs per key (prop:keybias); not the attempt cap


def keygen_abort():
    """Pr[Bin(5800, 9/16) < 2816] exactly: the sampler's abort (lem:keydist)."""
    n = KEYGEN_CANDIDATES
    num = sum(comb(n, j) * 9**j * 7 ** (n - j) for j in range(KEYGEN_NEED))
    return Fraction(num, 16**n)


def wilson_lower(k, n, z=1.96):
    """95% Wilson lower bound on a binomial proportion."""
    p = k / n
    return (p + z * z / (2 * n) - z * (p * (1 - p) / n + z * z / (4 * n * n)) ** 0.5) / (1 + z * z / n)


def deadline_iterations(p, S, J, bits):
    """Least j with J (1-p)^(S j) <= 2^-bits (prop:deadline; the 2^-H_inf term is negligible)."""
    j = 1
    while J * (1 - p) ** (S * j) > 2.0**-bits:
        j += 1
    return j


# --------------------------------------------------------------------- main
def main():
    print(f"accept: P_z = {float(P_Z):.6f} (exact rational), P_low ~ {P_LOW:.4f}, "
          f"p ~ {float(P_Z) * P_LOW:.4f}, measured {MEASURED['accept_rate']}")
    print("\nCommittee: -log2 Pr[Bin(c,1/3) >= (c+1)/2]")
    for c, b in committee_table():
        print(f"  c={c:5d}: {b:7.2f} bits")
    F, hy = committee_hyper()
    print(f"Committee sampled from N=10125, F={F} (hypergeometric):")
    for c, b in hy:
        print(f"  c={c:5d}: {b:7.2f} bits")
    print("\nSeats for honest majority under stake apportionment (f stake, |C| corrupt validators):")
    for f in (Fraction(1, 4), Fraction(3, 10), Fraction(33, 100)):
        for nc in (10, 33, 60):
            print(f"  f={float(f):.2f} |C|={nc:3d}: S >= {apportion_min_seats(f, nc)}")
    print("\nStorage: commit bytes/block C, permanent bytes/block P, ratio, TB/yr, MB/yr, retained GB")
    for r in storage_table():
        print("  N=%5d %s K=%4d C=%10.0f P=%8.2f ratio=%9.1f  %.3f TB/yr -> %.2f MB/yr  W=%.1f GB" % r)
    print("\nWitness pruning (ML-DSA-65): payload, pk-in-tx, bytes before, after, factor")
    for r in witness_table():
        print("  %5d %5s %6d %5d %6.1fx" % r)
    print("\nDAS (2D RS, 512-B shares, 2^-128 per node): N, data bytes, k, samples, miss, bytes/node/block")
    for r in das_table():
        print("  N=%5d data=%10.0f k=%4d s=%4d miss=%.5f per-node=%8.0f e=%d opening=%d fraud=%d" % r)
    print("ML-DSA-65 verify cost:", mldsa_verify_cost())
    print("Preprocessing floor (sponge rounds, online rounds, s/attempt, s/sig) at 50 ms:", preprocessing_floor())
    print("Epoch cadence: permanent bytes/block at K=600:", float(permanent_per_block(600)))
    print(f"\nSigning latency lower bound (rounds x one-way delay), MA ATLAS, p={MEASURED['accept_rate']:.3f}")
    for n, S, d, it, t, mb in speed_table():
        print(f"  n={n:3d} S={S} delta={d:3d}ms iters={it:5.2f} time={t:7.1f}s  MB/party/sig={mb:7.1f}"
              f"  Mbit/s at 10min={bandwidth_at_cadence(mb, 100):6.2f}")
    p_lo = wilson_lower(*MEASURED["accept_count"])
    print(f"\nKey setup: sampler abort 2^{lg(keygen_abort()):.2f}; acceptance 95% lower bound {p_lo:.3f}")
    for p, tag in ((MEASURED["accept_rate"], "measured"), (p_lo, "lower bound")):
        print(f"  {tag}: cap {KAPPA_DEFAULT} misses 2^{log2((1 - p) ** KAPPA_DEFAULT):.2f};"
              f" S=8, J=7, 2^-20 needs j={deadline_iterations(p, 8, 7, 20)}")
    if "--tex" in sys.argv:
        write_tex()


def write_tex():
    here = os.path.dirname(os.path.abspath(__file__))
    out = os.path.join(here, "..", "papers", "full", "numbers.tex")
    c = dict(committee_table())
    F, hy = committee_hyper()
    hyd = dict(hy)
    st = {(N, s, K): r for (N, s, K, *r) in [(r[0], r[1], r[2], *r[3:]) for r in storage_table()]}
    sp = {(n, S, d): (it, t, mb) for n, S, d, it, t, mb in speed_table()}
    m = []
    def mac(name, val):
        m.append(f"\\newcommand{{\\{name}}}{{{val}}}")
    mac("PzExact", f"{float(P_Z):.4f}")
    mac("PLow", f"{P_LOW:.3f}")
    mac("PAcc", f"{float(P_Z) * P_LOW:.3f}")
    for cc, name in ((63, "A"), (127, "B"), (255, "C"), (511, "D"), (1023, "E"), (1447, "F"), (1701, "G")):
        mac(f"CommBits{name}", f"{c[cc]:.1f}")
    mac("HyperBitsSixtyThree", f"{hyd[63]:.1f}")
    mac("HyperBitsTwoFiftyFive", f"{hyd[255]:.1f}")
    for N, name in ((100, "Hundred"), (180, "OneEighty"), (10000, "TenK")):
        C, P, ratio, tb, mby, wgb = st[(N, "ML-DSA-65", 100)]
        mac(f"CommitKB{name}", f"{C/1000:.0f}")
        mac(f"Ratio{name}", f"{ratio:,.0f}".replace(",", "{,}"))
        mac(f"TByr{name}", f"{tb:.2f}")
        mac(f"WGB{name}", f"{wgb:.0f}")
    C, P, ratio, tb, mby, wgb = st[(180, "ML-DSA-65", 100)]
    mac("PermBytesK", f"{P:.1f}")
    mac("PermMByr", f"{mby:.0f}")
    it, t, mb = sp[(255, 8, 50)]
    mac("SpeedIt", f"{it:.2f}")
    mac("SpeedSecFifty", f"{t:.0f}")
    mac("SpeedMB", f"{mb:.0f}")
    mac("SpeedMbit", f"{bandwidth_at_cadence(mb, 100):.1f}")
    it1, t1, _ = sp[(255, 8, 10)]
    mac("SpeedSecTen", f"{t1:.0f}")
    for N, data, kk, ss, miss, per, e_, opn, fr in das_table():
        tag = {180: "OneEighty", 10000: "TenK"}[N]
        mac(f"DasK{tag}", str(kk))
        mac(f"DasS{tag}", str(ss))
        mac(f"DasKB{tag}", f"{per/1000:.0f}")
        mac(f"DasMB{tag}", f"{data/1e6:.2f}")
        mac(f"DasTwoK{tag}", str(2 * kk))
        mac(f"DasOpenKB{tag}", f"{opn/1000:.1f}")
        mac(f"DasFraudKB{tag}", f"{fr/1000:.0f}")
    mac("DasEntryShares", str(das_table()[0][6]))
    c = mldsa_verify_cost()
    mac("VerKeyPerm", str(c["per_key_perm"]))
    mac("VerSigPerm", str(c["per_sig_perm"]))
    mac("VerSigMults", f"{c['per_sig_mults']:,}".replace(",", "{,}"))
    mac("VerSigNtts", str(c["per_sig_ntts"]))
    mac("VerTenKPerm", f"{c['per_sig_perm']*10000:,}".replace(",", "{,}"))
    mac("VerTenKMults", f"{c['per_sig_mults']*10000/1e8:.2f}")
    sp_, rounds_, att_, sig_ = preprocessing_floor()
    mac("PreSponge", str(sp_))
    mac("PreRounds", str(rounds_))
    mac("PreAttSec", f"{att_:.1f}")
    mac("PreSigSec", f"{sig_:.0f}")
    _, _, _, sig10 = preprocessing_floor(10)
    mac("PreSigSecTen", f"{sig10:.1f}")
    P600 = permanent_per_block(600)
    mac("PermBytesEpoch", f"{float(P600):.1f}")
    mac("RatioEpochOneEighty", f"{float(commit_bytes(180, 'ML-DSA-65') / P600):,.0f}".replace(",", "{,}"))
    mac("RatioEpochTenK", f"{float(commit_bytes(10000, 'ML-DSA-65') / P600):,.0f}".replace(",", "{,}"))
    lo, hi = MEASURED["round_cost_at_50ms"]
    mac("RoundCostLo", f"{lo:.2f}")
    mac("RoundCostHi", f"{hi:.2f}")
    a, b = MEASURED["MA_rounds_fit"]
    mac("ProjRounds", f"{a + b * PROJECTED_N:,.0f}".replace(",", "{,}"))
    itp, tp, mbp = sp[(PROJECTED_N, 8, 50)]
    mac("ProjSecFifty", f"{tp:.0f}")
    mac("ProjSecFiftyHi", f"{tp * hi:.0f}")
    reh = MEASURED["rehearsal"]
    r_lo, r_hi = reh["rounds"]
    reh_lo = reh["extra_s_per_attempt_50ms"] / (r_hi * 0.050)
    reh_hi = reh["extra_s_per_attempt_50ms"] / (r_lo * 0.050)
    mac("RehRoundCostLo", f"{reh_lo:.2f}")
    mac("RehRoundCostHi", f"{reh_hi:.2f}")
    mac("RehRounds", f"{r_lo:,}--{r_hi:,}".replace(",", "{,}"))
    mac("RehExtraSec", f"{reh['extra_s_per_attempt_50ms']:.0f}")
    k, nn = reh["accept_count"]
    mac("RehAccCount", f"{k}/{nn}")
    mac("RehAcc", f"{k / nn:.3f}")
    mac("RehPFifty", str(reh["s1_50ms_p50_p95"][0]))
    mac("RehPNinetyFive", f"{reh['s1_50ms_p50_p95'][1]:,}".replace(",", "{,}"))
    mac("RehSFourPFifty", str(reh["s4_50ms_p50_p95"][0]))
    mac("RehSFourPNinetyFive", f"{reh['s4_50ms_p50_p95'][1]:,}".replace(",", "{,}"))
    mac("RehSFourBatchSec", str(reh["s4_50ms_s_per_batch"]))
    mac("RehFleetPFifty", f"{reh['fleet_s4_50ms_p50_p95'][0]:.0f}")
    mac("RehFleetPNinetyFive", f"{reh['fleet_s4_50ms_p50_p95'][1]:.0f}")
    mac("RehFleetBatchSec", f"{reh['fleet_s4_50ms_s_per_batch']:.0f}")
    mac("RehFleetRetried", str(reh["fleet_s4_retried"]))
    g50, g95, gmax = reh["gate63_p50_p95_max"]
    mac("GateSixtyThreePFifty", f"{g50:.0f}")
    mac("GateSixtyThreePNinetyFive", f"{g95:,.0f}".replace(",", "{,}"))
    mac("GateSixtyThreeMax", f"{gmax:,.0f}".replace(",", "{,}"))
    mac("GateSixtyThreeBatchSec", f"{reh['gate63_s_per_batch']:.0f}")
    gk, gn = reh["gate63_accept_count"]
    mac("GateSixtyThreeAcc", f"{gk / gn:.3f}")
    mac("GateSixtyThreeOverHour", str(reh["gate63_over_1800"]))
    mac("ProjSecFiftyReh", f"{tp * reh_hi:,.0f}".replace(",", "{,}"))
    mac("SpeedSecFiftyReh", f"{sp[(255, 8, 50)][1] * reh_hi:.0f}")
    mac("ProjMB", f"{mbp:,.0f}".replace(",", "{,}"))
    mac("ProjMbit", f"{bandwidth_at_cadence(mbp, 100):.1f}")
    _, tp10, _ = sp[(PROJECTED_N, 8, 10)]
    mac("ProjSecTen", f"{tp10:.0f}")
    # tab:speed rows, generated so the table cannot drift from the inputs
    rows = []
    for n in (63, 255, PROJECTED_N):
        for S in (1, 8):
            _, t10, mb = sp[(n, S, 10)]
            _, t50, _ = sp[(n, S, 50)]
            label = f"{n:,}".replace(",", "{,}") + ("$^\\ast$" if n == PROJECTED_N else "")
            th = lambda x: f"{x:,.0f}".replace(",", "{,}")
            rows.append(f"{label} & {S} & {th(t10)}\\,s & {th(t50)}\\,s & {th(mb)} & {bandwidth_at_cadence(mb, 100):.1f}\\\\")
    m.append("\\newcommand{\\SpeedRows}{" + "\n".join(rows) + "}")
    best = sp[(63, 8, 10)][1] / BLOCK_S
    worst = (sp[(63, 8, 50)][1] / BLOCK_S, sp[(255, 8, 50)][1] / BLOCK_S)
    mac("SpeedBestFactor", f"{best:.0f}")
    mac("SpeedFiftyFactors", f"{worst[0]:.0f}--{worst[1]:.0f}")
    # sec-keysetup.tex
    p_meas, p_lo = MEASURED["accept_rate"], wilson_lower(*MEASURED["accept_count"])
    j = deadline_iterations(p_lo, 8, 7, 20)
    mac("KeygenCand", f"{KEYGEN_CANDIDATES:,}".replace(",", "{,}"))
    mac("KeygenNeed", f"{KEYGEN_NEED:,}".replace(",", "{,}"))
    mac("KeygenAbortLog", f"{lg(keygen_abort()):.2f}")
    mac("AccMeas", f"{p_meas:.3f}")
    mac("AccAttempts", str(MEASURED["accept_count"][1]))
    mac("AccLow", f"{p_lo:.3f}")
    mac("CapMissDefault", f"{log2((1 - p_meas) ** KAPPA_DEFAULT):.1f}")
    mac("CapMissDefaultLow", f"{log2((1 - p_lo) ** KAPPA_DEFAULT):.1f}")
    mac("DeadlineIters", str(j))
    mac("DeadlineCap", str(8 * j))
    mac("KeySetupRunCap", f"2^{{{int(log2(KEYSETUP_RUN_CAP))}}}")
    mac("KeySetupRunCapBits", f"{log2(KEYSETUP_RUN_CAP):.0f}")

    # Lean counts (lean_counts.py): audited theorem constants and written declarations
    sys.path.insert(0, here)
    import lean_counts as LC
    lc = LC.counts()
    assert all(bad == 0 for _, _, bad in lc.values()), "sorry or native_decide in the Lean sources"
    fmt = lambda v: f"{v:,}".replace(",", "{,}")
    mac("LeanAudit", fmt(LC.AUDITED["lean"]))
    mac("LeanGamesAudit", fmt(LC.AUDITED["lean-games"]))
    mac("LeanSrc", fmt(lc["lean"][1]))
    mac("LeanGamesSrc", fmt(lc["lean-games"][1]))
    mac("LeanGauss", str(LC.GAUSS_SEPARATE))

    with open(out, "w") as fh:
        fh.write("% generated by scripts/paper_numbers.py --tex; do not edit\n" + "\n".join(m) + "\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
