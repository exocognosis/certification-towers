# SHAKE256 on binary shares (prototype, semi-honest, internal, unreviewed)

Phase a of `mldsa65_sign_attempt.mpc` spends most of its rounds on SHAKE256 over
arithmetic bits: about 2,072 of the 2,322 rounds of an attempt at n = 3 (round profile,
`sim-results/round-profile/rounds.json`). Each Keccak round there costs 5 multiplication
rounds (4 for theta's parity polynomial, 1 for chi). On binary shares theta, rho, pi and
iota are local and chi is one AND layer, so a Keccak round costs 1.

## Probe

`mpc/Programs/Source/keccak_binary_probe.mpc` takes the 6,656 arithmetic bits of
mu || w1Encode(w1) (832 bytes, 7 SHAKE256 blocks), moves each bit to the binary circuit
with one daBit (open b + r - 2br, then XOR into r'), runs SHAKE256 with 64-bit binary lanes
and chi as one 1600-bit AND per Keccak round, and opens the 384-bit digest.

    compile.py -X -P 8380417 keccak_binary_probe 6656 384
    PLAYERS=<n> Scripts/atlas.sh keccak_binary_probe-6656-384 -v

Compiler: 6,656 daBits, 268,800 bit triples (168 AND layers of 1,600), 172 virtual
machine rounds. The digest matches `hashlib.shake_256` at n = 3, 7, 15 and 31.

| n | rounds (party 0, as the round profile) | time, all parties on one Mac |
|---|---|---|
| 3 | 417 | 0.05 s |
| 7 | 425 | 0.16-0.24 s |
| 15 | 441 | 0.92-0.96 s |
| 31 | 473 | 5.1 s |

Against about 2,072 rounds for the arithmetic SHAKE256, measured the same way. The rounds
include the probe's own input, setup and output; the integrated attempt has to be measured,
not added up. The times are with every party on one machine and grow fast with n; at large
n in one data centre local compute may dominate the round latency.

## MP-SPDZ's binary extraction matrix is not hyper-invertible (fixed by a patch)

ATLAS's binary circuit (`GC::AtlasShare`) is Shamir sharing over GF(2^8). Its random
sharings come from `Shamir<T>::get_hyper`, which builds
`M[i][j] = prod_{k != j} U(n + i - k) * U(j - k)^-1` with the differences taken in the
integers and then cast to the field. Over Z_q (q > 2n) that is the Lagrange basis of
`HyperInvertible.lean`. In characteristic 2, `U(a - b) != U(a) - U(b)`, and the matrix is
not hyper-invertible: `scripts/committee_signing/check_gf2n_hyper.py` finds singular
honest-column submatrices (the ones `get_randoms` needs for privacy) at a rate of about
1/256, as for a random matrix:

| n | honest sets tested | singular |
|---|---|---|
| 3, 5, 7 | all | 0 |
| 9 | all 126 | 1 ({0,1,3,4,6}) |
| 11 | all 462 | 1 |
| 15 | all 6,435 | 34 |
| 31 | 2,000 random | 9 |
| 63 | 2,000 random | 4 |

For a corrupt set whose complement is such a set, the extracted binary randomness is not
uniform given the corrupt parties' view. The prime-field circuit, which signing uses today,
is not affected.

`mpc/mp-spdz-patches/shamir-hyper-field.patch` takes the differences in the field,
`(U(n + i) - U(k)) / (U(j) - U(k))`, and refuses to run if the 2n - t points are not
distinct. Over Z_q the entries are unchanged (prime-field signing at n = 3 with the patched
build, semi-honest and malicious, matches the reference signature). Over GF(2^8) the matrix
is then the Lagrange basis on distinct points, which `submatrix_det_ne_zero` covers; the
checker finds no singular submatrix up to n = 127. Distinct points need 2n - t <= 256, so
binary circuits over GF(2^8) are limited to about n <= 170 (n <= 128 for `get_randoms(G, 0)`
with n rows); larger committees need a larger binary field.

`scripts/desktop/install.sh --binary` applies the patch (to its own MP-SPDZ copy; the baseline
build stays unpatched). `labelled_hyper_invertible` in
`HyperInvertible.lean` covers the patched matrix over any field.

## Under malicious-atlas-party.x

The overlay's share type names MP-SPDZ's malicious Shamir as its binary circuit
(`MaliciousCcdSecret`): bits embedded in GF(2^40), ANDs by Beaver multiplication with
triples checked by sacrifice, openings with full error detection (`MaliciousShamirMC`).
The probe runs under it unchanged, digest correct, in 378 rounds at n = 3 (203 online,
175 preprocessing): fewer than semi-honest ATLAS, since an AND layer is one opening round
online. A sacrifice in GF(2^40) passes a bad triple with probability about 2^-40, so
`malicious-atlas-party-gf128.x` (`Machines/malicious-atlas-party-gf128.cpp`, built with
`MALICIOUS_ATLAS_GF2N_LONG`) embeds the bits in GF(2^128) instead: digest correct, 380
rounds, twice the data (50 MB from party 0 at n = 3). It needs
`mpc/mp-spdz-patches/replicatedprep-gf2n-long.patch` (an opened bit read with `get_bit(0)`,
which every binary field type has; an earlier `get_word()` version did not compile for
atlas-party.x's GF(2^8)) and instantiates `Bit(gf2n_<int128>)` itself.

The extraction-matrix patch matters here too: MP-SPDZ's matrix over GF(2^40) and GF(2^128)
takes integer differences in the same way.

**daBits are not checked.** `AtlasPrep` inherits `SemiHonestRingPrep::buffer_dabits`, which
calls `buffer_dabits_without_check`: each party contributes a bit in both domains, and the
daBit is their XOR in each. Against a malicious minority:

- *Arithmetic half.* The XOR is computed with products, which the overlay records and
  checks. With phi(x) = 1 - 2x, phi(x xor y) = phi(x) phi(y) for any field elements, so
  r = phi^-1(phi(a) * (-1)^H), where a is the corrupt parties' combined contribution (any
  field element) and H the XOR of the honest bits. The opened c = b + r - 2br satisfies
  phi(c) = phi(a) * (-1)^(b xor H): it reveals b xor H, uniform, whatever a is.
- *Binary half.* r' = H + a' in GF(2^k). A non-bit a' enters SHAKE256 as a field element,
  and the opened digest can then reveal more than the hash of bits (an AND of b + a' with an
  honest bit h opens bh + a'h, both bh and h). This needs a check.
- *Consistency.* If both contributions are bits but differ, the hash input is w1 xor delta
  for a delta fixed by the corrupt parties. In the ROM that is harmless: a rejected
  attempt opens H(mu || w1 xor delta) at a point of high min-entropy (lemma `lem:minent`),
  and for an accepted one the simulator computes w1 from the public (c, z, h), as the
  adversary can, and programs H at mu || (w1 xor delta). The final signature then fails
  verification. (To be written into the other-openings lemma.)

The bitness check (`arith_to_binary` in the program): open r'^2 + r' for every binary daBit
half (one AND layer, in parallel with the conversion). In GF(2^k), x^2 + x = 0 exactly for x in {0, 1}; for honest parties
the opened value is a'^2 + a', a function of the corrupt contributions alone.

**Correction (2026-10-17): the arithmetic half needs a check too.** The paragraph above says a
non-bit arithmetic contribution "only changes what the opening reveals". That is incomplete. The
opened c satisfies phi(c) = phi(a)(-1)^(b xor H), so c is a or 1 - a. The binary circuit keeps only
the lowest bit of c (`convcintvec` takes `Integer::convert_unsigned(c)` bit by bit), and for a not a
bit, a and 1 - a have the same lowest bit, because q + 1 is even. A corrupt party could therefore make
the bit entering SHAKE256 independent of b, with no abort. The program now aborts unless every
opened c is 0 or 1 (c(c - 1) = 0). This is a public test on public values. It fails exactly when
phi(a) is not +-1, which does not depend on honest data, and it costs no communication.
- Tested: audit signatures at n = 3 under `atlas-party.x` and `malicious-atlas-party-gf128.x` are
  still byte-identical. A program with a forced non-bit arithmetic half aborts with "daBit
  arithmetic half is not a bit" before any byte of c~ is opened.
- The static opening audit now covers the binary openings (b xor r, r'^2 + r', the c~ bytes), and
  three new mutation tests check this.

**Still open: both halves bits, but different.** The hash input then becomes w1 xor delta. Planned:
a random-subset parity check across the two domains, one fresh masking daBit per check, with
soundness 2^-lambda (see the mixed-circuit plan).

## Full signatures (audit mode, `--theta binary`)

Every attempt's c~ and the signature equal the reference's; both verifiers accept. Rounds
are party 0's, per phase; all parties on one Mac. Without the daBit check (semi-honest):

| n | S | attempts | phase a | phase b |
|---|---|---|---|---|
| 3 | 1 | 1 + 10 + 18 | 446 | 160-164 |
| 3 | 2 | 1 batch | 462 | 203 |
| 3 | 4 | 5 batches | 495 | 267-273 |
| 7 | 1 | 2 | 468 | 164 |
| 15 | 1 | 2 | 508 | 164 |

With the daBit check, against the arithmetic SHAKE256 under the same protocol
(`sim-results/fri-queue/reports/malrand-n*.json`):

| protocol | n | S | attempts | phase a (wall) | phase b | arithmetic phase a (wall) |
|---|---|---|---|---|---|---|
| atlas-party | 3 | 1 | 11 | 449 (0.5 s) | 160 | 2,158 |
| malicious-atlas-party (GF(2^40)) | 3 | 1 | 2 | 372 (3.7 s) | 242 | 2,251 (7.5 s) |
| malicious-atlas-party-gf128 | 3 | 1 | 5 | 372 (2.8 s) | 242 | 2,251 (7.5 s) |
| malicious-atlas-party-gf128 | 7 | 1 | 6 | 396 (7.0 s) | 242 | 2,271 (14.0 s) |
| malicious-atlas-party-gf128 | 15 | 1 | 1 | 447 (23.0 s) | 250 | 2,311 (31.9 s) |
| malicious-atlas-party-gf128 | 3 | 4 | 13 batches | 461 (13.1 s) | 361 | |

A malicious attempt is about 614 rounds at n = 3 and 697 at n = 15, against 2,493 and 2,553.
Data per party rises (phase a at n = 15: 331 MB with GF(2^128)).

## Not covered

Before a binary SHAKE256 counts toward Route A:

- MP-SPDZ's malicious binary Shamir (Beaver, triple sacrifice, `MaliciousShamirMC`) read
  against the code, as A4 does for the prime-field overlay, and its soundness in the bound;
- the 6,656 openings of b + r - 2br and the consistency argument added to the
  other-openings lemma;
- desktop measurements: `install.sh --binary` applies the two patches, builds the GF(2^128)
  machine and runs the sweep with `--theta binary` (semi-honest only for n <= 128, see above);
  no large-n results yet.
