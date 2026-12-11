# Binary circuit under the overlay's own checks ("Option B"): status

Status: internal, unreviewed, work in progress (branch `proof/binary-overlay`). Date:
2026-10-17. MP-SPDZ `6a2256e` with both patches of `mpc/mp-spdz-patches`, built on
one Mac (Apple clang 21, arm64). This note records results only. It does not change the
proof note (`malicious-committee-security.md`); the lemma changes it needs are listed at the
end, for the author to write.

**2026-12-10:** `mpc/mp-spdz-patches` now also holds `pq-tls.patch` (TLS 1.3 only,
X25519MLKEM768, ML-DSA-65 certificates with subjectAltName DNS:P<i>, 256-bit cipher
suites, `verify_fail_if_no_peer_cert`) and `prng-256.patch` (ChaCha20 PRNG with 32-byte
seeds, 32-byte `octetStream::hash()`). The installer applies both to every build, not only
the binary pass. The results below were measured before these two patches; the binaries in
`~/Developer/mpspdz-binary-overlay` were rebuilt with them, and the stage 2–5 runs were not
repeated. OT-based protocols would read 32-byte seeds from 16-byte base-OT outputs in this
build and are unsupported in it.

Run command for every signing result below (all parties on one Mac):

    python3 scripts/committee_signing/run_committee_signing.py --mpspdz <MP-SPDZ copy> \
      --parties N --protocol <machine> --mode audit [--theta binary] \
      --seed 1111…(64 hex) --rnd 0303…(64 hex) --max-attempts 1 --reuse-compiled --report R.json

Pass: `python_verify`, `rustcrypto_verify` and `signature_matches_reference` all true.

## Stage 1: the check machinery over GF(2^k) [done]

**Choice of E: K = 1, E = GF(2^128), the share field itself.**

- X^6 − α is never irreducible in characteristic 2: every element of GF(2^k) is a square,
  so X^6 − α = (X^3 − √α)^2. Likewise X^16 − α = (X − α^{1/16})^16 over GF(2^8). A
  degree-16 extension of GF(2^8) would therefore need a general reduction polynomial in
  the four places where the prime path reduces by X^K − α (`ExtElement::operator*`,
  `ExtShare::operator*`, `prepare_ext_dot`, `prepare_acc`), i.e. edits to code the
  prime-field check runs.
- With K = 1 the prime-field path is literally unchanged (K stays 6 there; `K` is now
  `ext_degree<U>()`, 6 for prime fields and 1 in characteristic 2). The binary share field
  is the one `malicious-atlas-party-gf128.x` already uses (`Bit(gf2n_<int128>)`, the
  replicatedprep patch), and there is no limit n ≲ 127–170 from the 2n − t distinct
  points that GF(2^8) imposes.
- Cost: a binary share is 16 bytes instead of 1. Per AND that is still a constant per
  party (ATLAS), not linear in n. GF(2^8) with a degree-16 E is a possible later
  optimisation (16× less binary data), at the cost above.
- The check refuses to run over GF(2^k) with k < 128 (`check_field()`), so the GF(2^40)
  arithmetic `sgf2n` instance that `HonestMajorityFieldMachine` also builds cannot get a
  2^-34 check silently.
- The Lagrange points of the check are `U(1) … U(15)`; `gf2n_(int a)` embeds the bit
  pattern of a (`Math/gf2n.h:129`), so they are distinct and their differences are
  nonzero field elements, as `basis()` and `fold_point()` need.

**Soundness over E = GF(2^128)** (same formulas as Lemmas 2, 3, 8 with |E| = 2^128):

| Check | Bound |
|---|---|
| Product check, L levels | (1 + 14 L) / (2^128 − 8) |
| L = 5 (≤ 32,767 products) | 71 / 2^128 ≈ 2^-121.85 |
| L = 7 (≤ 2^21 − 1 products; phase a's binary check, 268,800 ANDs) | 99 / 2^128 ≈ 2^-121.37 |
| Opening check, inconsistent sharing (Lemmas 3, 8) | 2^-128 each |

**Code changes** (`mpc/mp-spdz-malicious-atlas/Protocols/`):
- `MaliciousAtlas.h`: `K = ext_degree<U>()`; declarations of `check_field()`, `domain()`,
  and two helpers for stage 4 (`record_product`, `coin_seed`), unused until then.
- `MaliciousAtlas.hpp`: the three prime-only guards (constructor, `verify_openings`,
  `verify`) replaced by `check_field()` (constructor keeps `init_alpha()` for prime fields
  only); verbose lines of the binary instance read `DZK binary check …` and
  `DZK binary opening check …` (prime-field lines unchanged); `DZKInjection` is per domain:
  `DZK_INJECT_BIN` for binary products.
- `MaliciousAtlasShare.h`: `DZK_INJECT_OPEN_BIN` for binary openings.

**Evidence that the prime-field build behaves identically.** Before any edit, then after
rebuilding `malicious-atlas-party.x`, `-test.x` and `-gf128.x` with the new headers:

- Prime field, `malicious-atlas-party.x`, n = 3, audit, `DZK_VERBOSE=1`: signature, all 19
  `DZK …` lines (check counts, product counts, levels, opening counts) and the
  measurements are identical before and after: phase a 2,252 rounds, 29.37 MB/party;
  phase b 250 rounds, 18.46 MB/party. All three verifications true.
- `malicious-atlas-party-gf128.x`, n = 3, `--theta binary`: identical before and after
  (phase a 372 rounds, 57.12 MB/party; phase b 250, 18.46 MB). All true.
- `malicious_injection.py --parties 3` with all eight scenarios (square, validity, adder,
  keccak, phase-b, opening, keygen, handover): all `as_expected: true` before and after,
  identical calibration and identical records field by field.
- One caveat: the first build in the copy recompiled `libSPDZ.so` from unchanged sources
  (copied files had new mtimes) while the "before" injection suite was running. The
  suite's results equal the after-run's exactly.

## Stage 2: a GC share type with the overlay's protocol [done, passes]

**Code** (new files only; the existing machines compile as before, `bit_type` changes only
under the new macro `MALICIOUS_ATLAS_BINCHK`):
- `GC/MaliciousAtlasBitShare.h`:
  - `GC::MaliciousAtlasBitShare<gf2n_long>` (the part share, after `GC::MaliciousCcdShare`):
    Shamir over GF(2^128), `Protocol = MaliciousAtlas<This>` (ATLAS ANDs, every AND recorded,
    the product check of stage 1), `MAC_Check = Direct_MC = CheckedShamirMC<This>` (king
    openings, recorded, the opening check with `MaliciousShamirMC`), `ShamirInput`.
  - `GC::CheckedVectorProtocol`: MP-SPDZ's `VectorProtocol` with `check()` forwarded to the
    part protocol. (`VectorProtocol` inherits the empty `ProtocolBase::check()`, so
    `ShareThread::check()` did nothing on the binary side.)
  - `GC::MaliciousAtlasBitSecret<gf2n_long>` (after `GC::MaliciousCcdSecret`): `TinyMC`,
    `CheckedVectorProtocol`, `CcdPrep`, `VectorInput`.
  - A check after every binary reveal: the part share shadows the static `reveal_inst`
    that `VectorSecret::reveal_inst` dispatches to; it runs MP-SPDZ's reveal (which checks
    before the opening, `GC/ShareSecret.hpp:256`) and then `ShareThread::check()`, so the
    values just opened are verified before the program prints or uses them. No MP-SPDZ
    file is edited.
  - `GC::MaliciousAtlasBitPrep`: the part prep. ATLAS needs no triples; random binary bits
    are refused (the program uses only daBits; no square roots exist in characteristic 2).
- `Machines/malicious-atlas-party-binchk.cpp` (and `-binchk-test.cpp` with
  `DZK_TEST_INJECTION`): `#define MALICIOUS_ATLAS_BINCHK`, so `MaliciousAtlasShare`'s
  `bit_type` is `GC::MaliciousAtlasBitSecret<gf2n_long>`.

**Completeness.** All binary operations reach the recorded paths: every GC AND
(`ShareThread::and_`, fast mode, partial blocks via `prepare_mult`, `andrsvec`) calls the
virtual `prepare_mul`/`finalize_mul`, which `VectorProtocol` forwards bit by bit. The
counts match the compiled program exactly: phase a's binary product checks record
6,144 (the program's r'·r' bitness ANDs) and 268,800 (= 24 rounds × 7 blocks × 1,600 chi
ANDs) products; the binary opening checks cover 6,144 (r'^2 + r') and 384 (c~) values.

**Run, n = 3, `--theta binary`, `malicious-atlas-party-binchk.x`:** accept on attempt 0;
c~ and the signature equal the reference's; python_verify, rustcrypto_verify,
signature_matches_reference all true. Signature byte-identical to the gf128 machine's and
the prime-field machine's run with the same seed.

    a: DZK binary check 1: 6144 products, 5 levels, passed
    a: DZK binary opening check: 6144 values, passed
    a: DZK binary check 2: 268800 products, 7 levels, passed      (before c~)
    a: DZK binary opening check: 384 values, passed               (after c~'s opening)

| machine (n = 3, binary) | phase a rounds | phase a MB/party | phase b rounds | phase b MB/party |
|---|---|---|---|---|
| malicious-atlas-party-gf128.x (Beaver + sacrifice) | 372 | 57.12 | 250 | 18.46 |
| malicious-atlas-party-binchk.x (this stage) | 593 | 12.32 | 250 | 18.46 |

More rounds: an ATLAS AND layer is two rounds (to the king and back) against Beaver's one
opening, plus the levels of the binary product check; less data, already at n = 3.

## Stage 3: error injection in the binary circuit [done, passes]

`scripts/committee_signing/malicious_injection.py` gains `--protocol` and `--theta`, a
calibration of the binary checks (`DZK binary check` / `DZK binary opening check` lines),
and binary scenarios run with
`--protocol malicious-atlas-party-binchk-test.x --theta binary`. Party 1 deviates:

| scenario | injection | aborted | c~ printed | reason | as expected |
|---|---|---|---|---|---|
| bin-and (a chi AND of SHAKE256) | `DZK_INJECT_BIN=1:140544:1` | yes | no | product check failed | yes |
| bin-open (the program's r'^2 + r' test) | `DZK_INJECT_OPEN_BIN=1:0` | yes | no | inconsistent sharing | yes |
| bin-ctilde (first bit of c~) | `DZK_INJECT_OPEN_BIN=1:6144` | yes | no | inconsistent sharing | yes |

- bin-and: every party's binary product check before c~ fails (`DZK binary check 2: 268800
  products, 7 levels, FAILED`, inside the REVEAL of c~).
- bin-open and bin-ctilde: the wrong share is recorded, so the opening check right after the
  binary opening, which reopens the combination with full error detection, finds an
  inconsistent sharing. In bin-ctilde this is the check added after binary reveals: it
  aborts inside the REVEAL of c~, before any c~ byte is printed. (Without it, MP-SPDZ's GC
  reveal checks only before opening, and the wrong c~ would have been printed.)
- Test-oracle fix: in binary mode the program prints the label "ctilde_byte " of the first
  byte before its reveal instruction runs, so `opened()` now counts c~ as opened only when
  a value follows the label. Every party's output was read directly: no c~ value was
  printed in any of the three runs. The prime-field scenarios print label and value
  together; they were not rerun after this change.
- The script also defines `dabit-flip` and `dabit-x`, which need stage 4's prep and are not
  yet run.

### Regression after the `opened()` change [passes]

`malicious_injection.py --parties 3` (`malicious-atlas-party-test.x`, prime field), all eight
scenarios, after the c~ detection change: all `as_expected: true`. The calibration is the
same as the first run's (the two new binary lists are empty). Every record matches the
first run's, except two whose reason legitimately varies from run to run, both within the
accepted reasons:
- square: "product check failed" this time, "square root of a non-square" before.
- opening: "inconsistent sharing" after 1 passed product check, "square root of a
  non-square" before.
  Whether r^2 + e is a square is a coin flip of the run, as the script's comment says.

## Stage 4: daBit bitness and consistency check [done, passes]

**Code.** `Protocols/MaliciousAtlasPrep.h` (new). Under `MALICIOUS_ATLAS_BINCHK` it is
`MaliciousAtlasShare`'s `LivePrep`; both binchk machines include it, and the other machines
are unchanged. `buffer_dabits`:
1. **Generation.** It makes N + λ daBits as `RingPrep::buffer_dabits_without_check`
   does: each of the t + 1 relevant parties contributes the same PRNG bit to both
   domains, and each half is the XOR (binary: a local sum; arithmetic: recorded
   products). N is MP-SPDZ's daBit batch, 6,144 here.
2. **Bitness.** Every binary half r' is recorded as a product claim r'·r' = r' for the
   binary product check.
3. **Subsets.** A coin of the arithmetic check (`MaliciousAtlas::coin_seed`), opened
   after all inputs are exchanged, seeds λ uniform subsets S_k of the first N.
4. **The two sides.** On the arithmetic side, P_k = φ(m_k)·∏_{i∈S_k} φ(r_i) with
   φ(x) = 1 − 2x, by a product tree over all k at once (recorded products, about
   ⌈log2(N/2)⌉ multiplication rounds). On the binary side,
   p'_k = m'_k + Σ_{i∈S_k} r'_i (local).
5. **Checks and comparison.** `check()` runs in both domains before anything is opened.
   Then P_k and p'_k are opened through the king, and `check()` runs in both domains
   again. Every party then requires p'_k ∈ {0, 1} and P_k = (−1)^{p'_k}. Otherwise it
   aborts with "daBit check failed".
6. **Masks.** The λ mask daBits are discarded; only the N checked daBits are buffered.

**Parameters.** λ = 40 by default; `DZK_DABIT_LAMBDA` sets it. The test build reads
`DZK_INJECT_DABIT=party:index[:x]`: flip that party's binary input bit for daBit `index`,
or with `:x` add the field element X to it.

**Soundness.** Let ψ_i = φ(r_i)·(−1)^{r'_i}, which is 1 for a consistent daBit whose two
halves are bits. A test passes iff ψ_{m_k}·∏_{S_k} ψ_i = 1. If ψ_j ≠ 1 for some j < N, then
S and S △ {j} cannot both pass, so each subset passes with probability at most 1/2. All λ
subsets pass with probability at most 2^-λ (2^-40 at λ = 40). The subsets are independent
and drawn after the daBits are fixed. This is the weakest term in the binary path's bound;
at λ = 40 it dominates the 2^-121 of the product check, and a larger λ costs only more
products in the same rounds. Each test opens one bit p'_k, uniform because of the mask's
honest contribution; P_k is ±1 and determined by it. A non-bit arithmetic half makes some
P_k ≠ ±1, which aborts too; the program's own c(c − 1) = 0 test also catches it.

**Positive run, n = 3, `--theta binary`, `malicious-atlas-party-binchk.x` (λ = 40).**
Accept on attempt 0. python_verify, rustcrypto_verify and signature_matches_reference are
all true, and the signature is byte-identical to stage 2's. Phase a's checks:

    a: DZK check 3: 128971 products, 6 levels, passed            (daBit XORs + product trees)
    a: DZK binary check 1: 6184 products, 5 levels, passed       (6,144 + 40 bitness claims)
    a: DZK opening check: 40 values, passed                      (the P_k)
    a: DZK binary opening check: 40 values, passed               (the p'_k)
    a: DZK daBit check: 6144 daBits, 40 subsets, passed
    a: DZK check 4: 6144 products, 5 levels, passed              (the program's 2br)
    a: DZK opening check: 6144 values, passed                    (c = b + r - 2br)
    a: DZK binary check 2: 6144 products, 5 levels, passed       (the program's r'·r')
    a: DZK binary opening check: 6144 values, passed
    a: DZK binary check 3: 268800 products, 7 levels, passed     (SHAKE256, before c~)
    a: DZK binary opening check: 384 values, passed              (after c~'s opening)

Phase a: 679 rounds and 13.59 MB/party with the daBit check, against 593 and 12.32 without.
Phase b is unchanged (250 rounds, 18.46 MB). The arithmetic subset sizes vary with the coin:
128,930 products in the calibration run, 128,971 here.

**Injections, n = 3** (`malicious-atlas-party-binchk-test.x --theta binary`, party 1 corrupt):

| scenario | injection | aborted | c~ printed | reason | as expected |
|---|---|---|---|---|---|
| dabit-flip (binary bit ≠ arithmetic bit, both bits) | `DZK_INJECT_DABIT=1:5` | yes | no | daBit check failed | yes |
| dabit-x (binary half = bit + X) | `DZK_INJECT_DABIT=1:5:x` | yes | no | product check failed (binary check 1, the bitness claims) | yes |
| bin-and | `DZK_INJECT_BIN=1:146728:1` | yes | no | product check failed | yes |
| bin-open | `DZK_INJECT_OPEN_BIN=1:40` | yes | no | inconsistent sharing | yes |
| bin-ctilde | `DZK_INJECT_OPEN_BIN=1:6184` | yes | no | inconsistent sharing | yes |

**The program's own binary bitness test is close to vacuous** (this note reports it; the
`.mpc` program is not changed):
- Code path. `mldsa65_sign_attempt.mpc:644` opens `(r2 & r2) ^ r2`, i.e. r'^2 + r', with
  `.reveal()`. The reveal goes through `TinyMC::finalize_raw` (`GC/TinyMC.h:77`), which
  rebuilds each opened bit as `part_MC->finalize_raw().get_bit(0)`: only the constant
  coefficient of the opened GF(2^128) element is kept. `to_regint_by_bit()` then sums
  those bits.
- Why it misses non-bits. With honest bit H and corrupt offset a', r' = H + a', and in
  characteristic 2, r'^2 + r' = a'^2 + a'. Squaring maps the coefficient of X^i to X^{2i}.
  So when deg a' < 64 there is no reduction, and the constant coefficient of a'^2 + a' is
  a'_0 + a'_0 = 0. The test reads 0 ("is a bit") for every such a', although the opened
  element is nonzero.
- Concrete example (field x^128 + x^7 + x^2 + x + 1, `Math/gf2n.cpp:44`): a' = X (0x2)
  gives r'^2 + r' = X^2 + X = 0x6, nonzero, but the bit read is 0, for H = 0 and H = 1.
  The same holds for a' = 0x3, 0x1234 and X^63 + X^2 + 1. Over 100,000 uniform 128-bit
  a', 50.3% pass. (A 20-line Python model of the field and of the program's test;
  its output is kept with the run evidence in
  `~/Developer/sim-results/binary-overlay-2026-10-17/stage5/tinymc-demo.txt`.)
- Consequence without stage 4. Under `malicious-atlas-party-gf128.x`, a corrupt party can
  make a binary daBit half a non-bit (e.g. H + X), and the program's test does not catch
  it. The opening check does not catch it either, because the opened value is the true
  one. Under the binchk machine, the r'·r' = r' claims catch it in the product check
  (dabit-x above). The arithmetic-side test c(c − 1) = 0 runs on cint and is not affected.

## Lemma changes the proof note needs (for the author to write)

The theorem text is not edited here. Paths: `MP-SPDZ/…` is MP-SPDZ `6a2256e` with both
patches, as built in the binchk copy; `overlay/…` is `mpc/mp-spdz-malicious-atlas/…` at this
branch's head. "Binary" means the binary circuit of `malicious-atlas-party-binchk.x`, with
shares over F = GF(2^128) (`x^128 + x^7 + x^2 + x + 1`, `MP-SPDZ/Math/gf2n.cpp:44`).

1. **Setting and Extension field.** Add a second share field, F = GF(2^128), for the binary
   circuit. Its challenge field is E_2 = F itself (K = 1), |E_2| = 2^128. X^6 − α cannot be
   used, because it is (X^3 − √α)^2 in characteristic 2. The value, consistency and H₀
   definitions carry over verbatim.
   - K = 1 in characteristic 2: `overlay/Protocols/MaliciousAtlas.h:105` (`ext_degree`) and
     `:115`.
   - The check refuses k < 128: `overlay/Protocols/MaliciousAtlas.hpp:349-358`
     (`check_field`, called from `verify`, `verify_openings` and `coin_seed`).
   - E = F_q[X]/(X^6 − 7) is still initialised for prime fields only: `MaliciousAtlas.hpp:224`.
2. **Protocol description, steps 1–3.** Binary ANDs use the same ATLAS multiplication over
   F and are recorded.
   - Path: GC AND → `VectorProtocol::prepare_mul`/`finalize_mul`
     (`MP-SPDZ/GC/VectorProtocol.hpp:40, 64`) → `MaliciousAtlas::prepare_mul`/`finalize_mul`,
     which records each AND.
   - Binary openings go through the king and are recorded:
     `overlay/Protocols/CheckedShamirMC.h:79`.
   - There are no random binary bits; the part prep refuses them:
     `overlay/GC/MaliciousAtlasBitShare.h:76`.
   - daBits come from `overlay/Protocols/MaliciousAtlasPrep.h` (item 10).
3. **Step 7 (Placement).** Binary checks run at every binary reveal, before and after it:
   - before: `MP-SPDZ/GC/ShareSecret.hpp:260` (`party.check()` in `reveal_inst`);
   - after: `overlay/GC/MaliciousAtlasBitShare.h:139-142` (shadowing `reveal_inst`, reached
     through `MP-SPDZ/GC/instructions.h:70` → `GC/TinySecret.h:93-95`);
   - `ShareThread::check()` reaches the binary check only through the forwarding in
     `overlay/GC/MaliciousAtlasBitShare.h:196-198`. MP-SPDZ's `VectorProtocol` inherits the
     empty `ProtocolBase::check()` (`MP-SPDZ/Protocols/Replicated.h:150`).
   - The binary prep calls `check()` directly in both domains: `MaliciousAtlasPrep.h:250-251,
     260-261`.
   - Nothing assumes the binary `post_run` check runs (`MP-SPDZ/Processor/Processor.hpp:127`).
4. **Lemma 1 (additive errors).** It holds over F for the binary circuit. The argument uses
   only Shamir and hyper-invertibility over a field.
   - In characteristic 2 it needs the patched extraction matrix (item 7) and reconstruction
     factors computed with field differences, `(U(other+1) − U(target+1)) / (U(other+1) −
     U(i+1))`: `MP-SPDZ/Protocols/Shamir.hpp:34`.
   - The share points are the field elements U(i+1): `MP-SPDZ/Protocols/ShamirInput.hpp:39`.
   - `gf2n_(int)` embeds the bit pattern: `MP-SPDZ/Math/gf2n.h:129`.
5. **Lemma 2 (product check soundness).** For the binary check, ε_prod,2(N) = (1 + 14 L) /
   (2^128 − 8): 2^-121.85 at L = 5 and 2^-121.37 at L = 7 (phase a's binary check: 268,800
   ANDs, 7 levels).
   - The Lagrange points are U(1) … U(15), pairwise distinct with invertible differences
     (`gf2n.h:129`).
   - The fold point avoids U(1) … U(8): `MaliciousAtlas.hpp:477-485`.
   - The proof is unchanged: it only uses that E is a field and that the points are
     distinct.
   - New claims in the binary record, r'·r' = r' (item 10), are product claims like any
     other. Their soundness is the same ε.
6. **Lemma 3 and Lemma 8.** They hold over F with 1/|E_2| = 2^-128 per opening check and per
   inconsistent sharing. θ − θ′ is invertible in F, so the quotient argument of Lemma 8,
   item 2, is unchanged.
7. **Lemma 5 (coins).** Binary checker randomness and binary coins come from
   `Shamir::get_randoms` over F. Column invertibility needs the patched matrix with field
   differences and distinct points: `MP-SPDZ/Protocols/Shamir.hpp:242-262`, with the throw at
   `:245` if the 2n − t points are not distinct (never, for GF(2^128) and any feasible n).
   The Lean statement `labelled_hyper_invertible` covers that matrix over any field. A
   binary coin is one sharing (K = 1).
8. **Lemma 6 (what a check reveals).** The binary product check reveals uniform final X, Y in
   F with Z = XY, by the same padding argument (the padding sits at position 0 and its
   Lagrange coefficient is nonzero, `MaliciousAtlas.hpp:492` ff.). Add the daBit check's
   openings (item 10).
9. **Lemma 7 (nothing leaks before detection).**
   - (a) Binary: no square-root bits exist in characteristic 2, and the binary circuit makes
     no random bits (item 2). The only binary randomness is the daBit halves, whose bitness
     is a recorded claim and is verified before anything depending on them is opened
     (`MaliciousAtlasPrep.h:193, 250-251`).
   - (b) Extend it to binary reveals, using the checks of item 3.
   - Add a new item (d): openings truncated by TinyMC. `MP-SPDZ/GC/TinyMC.h:77` keeps only
     bit 0 of each opened element, after the opening check has verified the full element.
     This is safe only because every binary value is a bit: daBit halves (claimed bits),
     public constants, and XOR and AND of bits. That needs the premise that the program
     takes **no binary inputs from parties** (`VectorInput` is unused in the signing
     program); otherwise an input's bitness would be unchecked.
10. **New lemma: daBit consistency** (`overlay/Protocols/MaliciousAtlasPrep.h`).
    - Statement: after the daBit check passes, every one of the N buffered daBits has two
      halves that are bits and equal, except with probability 2^-λ (λ = 40 by default,
      `DZK_DABIT_LAMBDA`), plus the product-check and opening-check terms of the checks it
      runs.
    - Proof sketch: the ψ_i argument of the stage 4 section. Each subset passes with
      probability ≤ 1/2 if some ψ_j ≠ 1, over subsets drawn after all contributions are
      fixed.
    - What it reveals: per subset, one bit p'_k, uniform given the mask's honest
      contribution, and P_k = (−1)^{p'_k}. Simulatable from a uniform bit.
    - Code facts:
      - generation and exchange of all binary contributions before the coin:
        `MaliciousAtlasPrep.h:150` (binary `input.exchange()`), and the arithmetic halves
        through recorded XOR products (`MP-SPDZ/Protocols/ReplicatedPrep.hpp:723`) before
        `:196`;
      - the coin: `:196` (`coin_seed`, `MaliciousAtlas.hpp:325`, an arithmetic coin covered
        by Lemma 5), and subsets from the A3 PRNG: `:201-203`;
      - the bitness claims: `:193`;
      - checks in both domains before the openings: `:250-251`;
      - openings: `:256, 258`;
      - checks after the openings: `:260-261`;
      - the comparison, requiring p' ∈ {0, 1}: `:267-278`;
      - only the first N are buffered, so the masks are discarded: `:280-281`.
    - Supersedes the ROM consistency argument ("both halves bits, but different") in
      `binary-keccak.md`. It may still be cited as defence in depth.
11. **Other-openings lemma.** Add, per daBit batch, the λ values P_k and the λ bits p'_k
    (item 10). Also add the 6,144·S openings of c = b + r − 2br, each uniform given a
    consistent daBit (which item 10 now provides), and the program's r'^2 + r' openings
    (all zero for bits). Record that the program's own binary bitness test is close to
    vacuous because of the TinyMC truncation (stage 4 section), so the proof must rely on
    item 10, not on that test.
12. **Theorem.**
    - Premises: drop "no binary circuits". Replace it with "binary circuits over GF(2^128)
      under `malicious-atlas-party-binchk.x`, with no binary inputs from parties, and no
      random binary bits". Add daBits to the allowed preprocessing.
    - Distance bound: add C_prod,2 · ε_prod,2 + C_open,2 · 2^-128 + C_dabit · 2^-λ, where
      C_dabit counts daBit batches (one per attempt batch at the default batch size; λ = 40
      gives 2^-40 per batch, the dominant term).
    - The per-attempt number in "The numbers for the signing program" changes from about
      2^-127.6 (2^-129 when this plan was written) to about 2^-40 at λ = 40, or 2^-λ in general. With λ = 128 the binary path's
      total is about 2^-119.
13. **A4 (implementation matches the description).** Add the code facts above to the read
    list and to `check_mpspdz_invariants.py` (done: `check_mpspdz_invariants.py` checks them, 2026-10-18):
    - `GC/ShareSecret.hpp:260`, the check before a binary reveal;
    - `GC/TinySecret.h:93-95`, the dispatch to the part share's `reveal_inst`;
    - `Protocols/Replicated.h:150`, the empty base `check()` that the overlay overrides;
    - `GC/VectorProtocol.hpp:40, 64`, ANDs reaching the part protocol;
    - `GC/TinyMC.h:77`, the truncation;
    - `Protocols/Shamir.hpp:34` and `:242-262`, the field-difference formulas;
    - `Protocols/ShamirInput.hpp:39`, the share points.

## Stage 5: measurements [done; gf128 at n = 31 not measurable on this Mac]

Host: the 16 GB Mac (Apple silicon), all parties on loopback TCP, one attempt, audit mode,
the same seed and rnd for every row (attempt 0 accepted everywhere). "Per attempt" is
phase a + phase b; phase key (2 rounds, 0.02 MB) is excluded. Rounds are party 0's, and MB
is MP-SPDZ's global data sent divided by n, both as `run_committee_signing.py` reports
them. Every row has python_verify, rustcrypto_verify and signature_matches_reference true,
and the same signature (c~ = c573216cbc78c186…).

Commands (`~/Developer/sim-results/binary-overlay-2026-10-17/stage5/sweep.sh 3 7 15`,
then `sweep.sh 31`), for each N and each (machine, theta) in
(malicious-atlas-party-binchk.x, binary), (malicious-atlas-party-gf128.x, binary),
(atlas-party.x, binary), (malicious-atlas-party.x, parity):

    CARGO_TARGET_DIR=<repo>/target \
    python3 scripts/committee_signing/run_committee_signing.py \
      --mpspdz <mp-spdz-binary-overlay> --parties N \
      --protocol <machine> --mode audit --theta <theta> \
      --seed 1111111111111111111111111111111111111111111111111111111111111111 \
      --rnd 0303030303030303030303030303030303030303030303030303030303030303 \
      --max-attempts 1 --reuse-compiled --report <machine>-<theta>-nN.json

λ = 40 (the default; `DZK_DABIT_LAMBDA` unset). Reports and logs:
`~/Developer/sim-results/binary-overlay-2026-10-17/stage5/`.

| n | machine | theta | rounds a | rounds b | rounds/attempt | MB/party a | MB/party b | MB/party/attempt | max RSS/party (MB) | verified |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | binchk (this branch, λ = 40) | binary | 679 | 250 | 929 | 13.59 | 18.46 | 32.05 | 121 | True |
| 3 | gf128 (Beaver + sacrifice) | binary | 372 | 250 | 622 | 57.12 | 18.46 | 75.57 | 131 | True |
| 3 | atlas-party (semi-honest) | binary | 449 | 164 | 613 | 6.01 | 17.09 | 23.10 | 56 | True |
| 3 | malicious-atlas-party (arithmetic SHAKE256) | parity | 2252 | 250 | 2,502 | 29.37 | 18.46 | 47.83 | 198 | True |
| 7 | binchk (this branch, λ = 40) | binary | 703 | 250 | 953 | 17.87 | 23.91 | 41.77 | 117 | True |
| 7 | gf128 (Beaver + sacrifice) | binary | 396 | 250 | 646 | 150.99 | 23.91 | 174.90 | 128 | True |
| 7 | atlas-party (semi-honest) | binary | 471 | 168 | 639 | 8.33 | 22.94 | 31.26 | 62 | True |
| 7 | malicious-atlas-party (arithmetic SHAKE256) | parity | 2272 | 250 | 2,522 | 37.89 | 23.91 | 61.80 | 208 | True |
| 15 | binchk (this branch, λ = 40) | binary | 753 | 250 | 1,003 | 20.49 | 26.14 | 46.64 | 143 | True |
| 15 | gf128 (Beaver + sacrifice) | binary | 447 | 250 | 697 | 330.88 | 26.14 | 357.03 | 188 | True |
| 15 | atlas-party (semi-honest) | binary | 511 | 175 | 686 | 9.64 | 26.71 | 36.35 | 60 | True |
| 15 | malicious-atlas-party (arithmetic SHAKE256) | parity | 2312 | 250 | 2,562 | 41.40 | 26.14 | 67.54 | 218 | True |
| 31 | binchk (this branch, λ = 40) | binary | 849 | 250 | 1,099 | 22.66 | 27.19 | 49.86 | 168 | True |
| 31 | gf128 (Beaver + sacrifice) | binary | – | – | – | – | – | – | – | not measured: loopback ENOBUFS (see text) |
| 31 | atlas-party (semi-honest) | binary | 591 | 168 | 759 | 11.16 | 25.97 | 37.13 | 84 | True |
| 31 | malicious-atlas-party (arithmetic SHAKE256) | parity | 2392 | 250 | 2,642 | 43.17 | 27.19 | 70.36 | 201 | True |

**Reading the table.**
- **Data per party.** For phase a under the gf128 machine, data per party grows linearly
  with n: 57 → 151 → 331 MB from n = 3 to 15. This matches Andrew's desktop:
  1,427 / 2,137 / 2,849 MB at n = 63 / 95 / 127. Under binchk it is nearly flat:
  13.6 → 17.9 → 20.5 → 22.7 MB from n = 3 to 31. That is about 2× the semi-honest binary
  circuit (11.2 MB at n = 31), and at n = 15 it is 16× less than gf128. The whole attempt
  at n = 31 is 49.9 MB per party, against 70.4 MB for the arithmetic SHAKE256 under the
  same malicious protocol.
- **Rounds.** binchk costs about 300 more rounds per attempt than gf128 (929 vs 622 at
  n = 3), for three reasons:
  - an ATLAS AND layer is two rounds against Beaver's one;
  - the binary product checks add their levels;
  - the daBit check adds about 86 (product tree and checks).

  It is still well under half of the arithmetic SHAKE256's: 1,099 vs 2,642 rounds at
  n = 31. On a network where rounds cost more than bandwidth, gf128 has fewer rounds but
  its per-party data is linear in n. binchk trades about 300 rounds for constant data.
- **Memory.** binchk's peak RSS per party is 117–168 MB, against 128–188 MB for gf128,
  56–84 MB for semi-honest and about 200–218 MB for arithmetic. n = 31 ran without heavy
  swapping (swap use stayed around 1.9–2.5 GB of a 3 GB swap file throughout).
- **gf128 at n = 31: not measured.** It failed twice, both times in phase a with
  `write_some: No buffer space available [system:55]` (ENOBUFS) on most parties, then
  broken pipes. Peak RSS was 176 MB per party, so this is not memory. macOS's loopback
  socket buffers run out under the machine's broadcast volume, which would be about
  700 MB per party at n = 31 by the linear trend. I did not change system network
  settings. Andrew's desktop has this machine at n = 63 to 127 (numbers above).
- **Wall times are not in the table.** The n = 15 runs overlapped a period when the Mac
  was asleep or heavily loaded: the arithmetic run's wall was 1,439 s, against about
  32 s in binary-keccak.md. Wall times are in the JSON reports but are not comparable
  across rows.
