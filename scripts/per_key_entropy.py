#!/usr/bin/env python3
"""Per-key min-entropy of HighBits(A y) for ML-DSA-65, from the public seed rho.

FIPS 204 ExpandA (Algorithm 32) samples A-hat directly in the NTT domain:
A-hat[r][s] = RejNTTPoly(rho || s || r). Slot j of the NTT is the 6x5 matrix
of j-th coefficients. For a 5-row block I, d_I = sum_j dim ker A-hat_I[j] over
F_q, and Lemma (strong min-entropy) gives, for every key with that A,
    H_inf(HighBits(A y)) >= 1280*log2(2*gamma1/(2*gamma2+1)) - 20*min_I d_I.

Run:  python3 -I per_key_entropy.py [n_seeds] [--seed S]   (deterministic: seed i is
          SHAKE256("certification-towers/per-key-entropy" || S || i)[:32]; defaults n = 200, S = 0)
      python3 -I per_key_entropy.py [n_seeds] --random      (fresh os.urandom seeds)
      python3 -I per_key_entropy.py --rho <64 hex>   (one public key's rho)
      python3 -I per_key_entropy.py --selftest [n]   (validate ExpandA against the
          Rust FIPS 204 implementation (committee_signing_reference): rebuild the public key from
          this file's A-hat and the key's s1, s2, and compare byte for byte)
"""
import hashlib
import os
import sys
from math import log2

Q = 8380417
K, L = 6, 5
GAMMA1, GAMMA2 = 2 ** 19, (Q - 1) // 32
H1 = 1280 * log2(2 * GAMMA1 / (2 * GAMMA2 + 1))


def rej_ntt_poly(seed34: bytes):
    """FIPS 204 Algorithm 30 (RejNTTPoly): 256 coefficients < q from SHAKE128."""
    out = []
    stream = hashlib.shake_128(seed34).digest(3 * 256 * 2)
    pos = 0
    while len(out) < 256:
        if pos + 3 > len(stream):
            stream = hashlib.shake_128(seed34).digest(len(stream) * 2)
        b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2] & 127
        pos += 3
        z = b0 + 256 * b1 + 65536 * b2
        if z < Q:
            out.append(z)
    return out


def expand_a(rho: bytes):
    return [[rej_ntt_poly(rho + bytes([s, r])) for s in range(L)] for r in range(K)]


def rank_mod_q(rows):
    m = [list(r) for r in rows]
    rank, ncols = 0, len(m[0])
    for c in range(ncols):
        piv = next((i for i in range(rank, len(m)) if m[i][c] % Q), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][c], Q - 2, Q)
        m[rank] = [x * inv % Q for x in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % Q for x, y in zip(m[i], m[rank])]
        rank += 1
    return rank


def kernel_dims(ahat):
    """d_I for each 5-row block I (drop one of the 6 rows)."""
    ds = []
    for drop in range(K):
        rows_idx = [r for r in range(K) if r != drop]
        d = 0
        for j in range(256):
            mat = [[ahat[r][s][j] for s in range(L)] for r in rows_idx]
            d += L - rank_mod_q(mat)
        ds.append(d)
    return ds


def selftest(n):
    """Rebuild pk = rho || t1 with this file's ExpandA and compare with Rust's keygen."""
    import json, pathlib, subprocess
    repo = pathlib.Path(__file__).resolve().parents[4]
    sys.path.insert(0, str(repo / "scripts" / "committee_signing"))
    import mldsa65_ref as R
    cli = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", repo / "target")) / "debug" / "committee_signing_reference"
    if not cli.exists():
        sys.exit(f"build it first: cargo build --features raw-real-mldsa --bin committee_signing_reference ({cli})")
    for i in range(n):
        seed = os.urandom(32)
        rust_pk = json.loads(subprocess.check_output([str(cli), "keygen", "--seed", seed.hex()]))["public_key"]
        key = R.keygen_from_seed(seed)                      # s1, s2 from FIPS 204 ExpandS
        ahat = expand_a(key["rho"])                          # this file's ExpandA
        t = [R.poly_add(row, s2) for row, s2 in zip(R.mat_vec(ahat, key["s1"]), key["s2"])]
        t1 = [[R.power2round(c)[0] for c in poly] for poly in t]
        mine = R.pk_encode(key["rho"], t1).hex()
        assert mine == rust_pk, f"seed {seed.hex()}: public key mismatch"
        assert ahat == R.expand_a(key["rho"])
    print(f"selftest: {n} seeds, public keys rebuilt from this ExpandA match Rust byte for byte")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--selftest":
        selftest(int(sys.argv[2]) if len(sys.argv) > 2 else 10)
        return
    if len(sys.argv) > 2 and sys.argv[1] == "--rho":
        ds = kernel_dims(expand_a(bytes.fromhex(sys.argv[2])))
        print(f"d_I per block: {ds}; H_inf >= {H1 - 20 * min(ds):.1f} bits")
        return
    args = sys.argv[1:]
    fresh = "--random" in args
    master = 0
    if "--seed" in args:
        master = int(args[args.index("--seed") + 1])
        del args[args.index("--seed"):args.index("--seed") + 2]
    args = [a for a in args if a != "--random"]
    n = int(args[0]) if args else 200
    hist = {}
    for i in range(n):
        rho = os.urandom(32) if fresh else derived_rho(master, i)
        ds = kernel_dims(expand_a(rho))
        hist[min(ds)] = hist.get(min(ds), 0) + 1
    how = "fresh random seeds" if fresh else f"deterministic seeds (--seed {master})"
    print(f"{n} {how}: min_I d_I histogram {hist}; "
          f"H_inf >= {H1:.1f} bits whenever min d = 0")


def derived_rho(master: int, i: int) -> bytes:
    """rho_i = SHAKE256("certification-towers/per-key-entropy" || master || i)[:32], u64 big-endian."""
    return hashlib.shake_256(b"certification-towers/per-key-entropy"
                             + master.to_bytes(8, "big") + i.to_bytes(8, "big")).digest(32)


if __name__ == "__main__":
    main()
