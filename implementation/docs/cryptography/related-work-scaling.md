# Related Work and Scaling Claim Boundary

Status: publication-facing related-work boundary. Date: 2026-09-28.
Sources were checked against ePrint, arXiv, USENIX, and NIST CSRC pages on
that date. Venue and version details change; recheck before citing in a
paper.

## Standardization context

NIST IR 8214C, *NIST First Call for Multi-Party Threshold Schemes*
(Brandão and Peralta), was finalized on 2026-01-20. ML-DSA signing is
subcategory N1.4 and ML-DSA key generation falls under N4. The call defines
party-size classes: small (4 to 8), medium (9 to 64), large (65 to 1,024),
and enormous (more than 1,024). Preview writeups and talks ran through MPTS
2026 (January), TCPT2 (July), and TCPT3 (September and October 2026).
Submission packages are expected no earlier than 2027-03-01.

The repository's 6,667-of-10,000 target is in the enormous class.

Sources:

- [NIST IR 8214C](https://csrc.nist.gov/pubs/ir/8214/c/final)
- [NIST threshold call, Phase 1 to 3 previews](https://csrc.nist.gov/Projects/threshold-cryptography/tcall-1)

## Quorus

Quorus (Bienstock, de Castro, Escudero, Polychroniadou, Takahashi; USENIX
Security 2026) is an MPC-based threshold ML-DSA protocol. Its signatures and
keys verify under the unmodified ML-DSA verifier. It assumes an honest
majority (`t < n/2`), is UC-secure, generates keys inside the MPC, and
benchmarks up to 63 parties. A full ML-DSA-65 signature takes tens of online
rounds, fewer with parallel attempts.

The Quorus paper states that its protocol is scalable to any number of parties.
This is a protocol-level claim. It does not establish practical operation at a
6,667-party validator quorum.

The NIST MPTS 2026 Quorus presentation describes a practical design target of
medium-sized signer groups, for example up to 64 parties, under an honest
majority assumption. This is a stated design and evaluation scope. It is not a
mathematical party limit.

Sources:

- [Quorus ePrint 2025/1163](https://eprint.iacr.org/2025/1163)
- [NIST MPTS 2026 Quorus presentation](https://csrc.nist.gov/presentations/2026/mpts2026-3b6)

## Other standard-verifier constructions

- **Efficient Threshold ML-DSA** (Celi, del Pino, Espitau, Niot, Prest; USENIX
  Security 2026; [ePrint 2026/013](https://eprint.iacr.org/2026/013)).
  Standard ML-DSA output for `2 <= T <= N <= 6`, three rounds per attempt,
  dishonest majority, game-based security, with a DKG or sharing of an
  existing key. It uses short replicated secret sharing with per-party
  hyperball rejection sampling. An earlier poster was titled "Efficient
  Threshold ML-DSA up to 6 Parties" (CCS 2025). The ML-DSA half of the
  withdrawn ePrint 2025/1166 moved here. This work is the basis of the NIST
  preview "Mithril".
- **Trilithium** (Dufka, Kravtšenko, Laud, Snetkov; ESORICS 2026;
  [ePrint 2025/675](https://eprint.iacr.org/2025/675)). Two-party
  distributed ML-DSA signing with standard output, UC-secure, with a trusted
  correlated-randomness provider.
- **THED** (Park, Passelègue, Stehlé; ACM CCS 2026;
  [ePrint 2026/638](https://eprint.iacr.org/2026/638)). Dilithium signing
  under threshold FHE, with standard output, arbitrary `t` and `n` (reported to
  128 decryptors), and two rounds. It proves passive security only, uses a
  trusted dealer in its main description, and replaces SHAKE mask generation
  with a PRF.
- **Threshold Signatures as-a-Service** (Rambaud, Roth, Urban;
  [ePrint 2026/814](https://eprint.iacr.org/2026/814), preprint). A variant of
  Celi et al. with one online round in a client-plus-relayer model.

Several of these schemes modify the signing algorithm. Their signatures are
accepted by the standard verifier, but their signing distribution is not the
FIPS 204 one. NIST calls such schemes "interchangeable". This repository's
MPC path computes the exact FIPS 204 `ExpandMask` instead.

## Non-standard lattice threshold signatures

These thresholdize cleanly but do not emit ML-DSA signatures:

- **Threshold Raccoon** (del Pino et al.; EUROCRYPT 2024;
  [ePrint 2024/184](https://eprint.iacr.org/2024/184)). Three rounds, up to
  1,024 signers, about 13 KiB signatures, trusted key generation.
- **Ringtail** (Boschini et al.; IEEE S&P 2025;
  [ePrint 2024/1113](https://eprint.iacr.org/2024/1113)). Two rounds with a
  preprocessable first round, up to 1,024 parties, 13.4 KB signatures, trusted
  dealer.
- **Hermine** (Borin et al.; ASIACRYPT 2026;
  [ePrint 2026/419](https://eprint.iacr.org/2026/419)). Raccoon-based,
  identifiable aborts, proactive security, up to 64 parties, 11 KB signatures.

## Proof-based and aggregate alternatives

- **Hash-based multi-signatures** (Drake, Khovratovich, Kudinov, Wagner; IACR
  CiC 2025; [ePrint 2025/055](https://eprint.iacr.org/2025/055)). XMSS-style
  signatures with SNARK aggregation. This is the basis of Ethereum's
  [post-quantum plan](https://pq.ethereum.org) (leanXMSS with leanVM
  aggregation).
- **LaBRADOR Falcon aggregation**
  ([ethresear.ch, 2025](https://ethresear.ch/t/lattice-based-signature-aggregation/22282);
  Aardal et al., CRYPTO 2024, [ePrint 2024/311](https://eprint.iacr.org/2024/311)).
  Aggregating 10,000 Falcon-512 signatures gives a proof of about 74 KB, with
  about 2.65 s verification.
- **Lattice-based synchronous signatures** (Boneh, Chen, Datta;
  [ePrint 2026/2121](https://eprint.iacr.org/2026/2121), preprint).
  Aggregatable and thresholdizable signatures for proof-of-stake validators,
  with a one-time trusted setup. Not ML-DSA.

## Cautionary results

- **TALUS** (Kao, Chang; [arXiv 2603.22109](https://arxiv.org/abs/2603.22109);
  NIST TCPT2 preview) claims FIPS-204-exact threshold ML-DSA. Two published
  key-recovery attacks target it:
  [ePrint 2026/1386](https://eprint.iacr.org/2026/1386) (a passive observer
  recovers the key) and [ePrint 2026/1668](https://eprint.iacr.org/2026/1668)
  (two transcripts recover `s1` in TALUS-MPC v4). This repository does not
  treat TALUS as a migration candidate unless a repaired version is published
  and independently reviewed.
- **FIPS 204-Compatible Threshold ML-DSA via Shamir Nonce DKG** (Kao;
  [arXiv 2601.20917](https://arxiv.org/abs/2601.20917), earlier titled "via
  Masked Lagrange Reconstruction"). This single-author preprint is not peer
  reviewed. Its deployment profiles are the source of this repository's
  "Profile P1" naming. Key shares come from a trusted dealer, and nonce-share
  privacy holds only for signing sets of 17 or fewer. The repository uses P1
  only as a coordinator-assisted compatibility baseline, not as evidence of
  threshold security.

## Repository Claim

The repository does not claim that published threshold ML-DSA protocols have a
hard 64-party limit. It also does not claim that protocol-level arbitrary-party
support proves practical quorum-scale execution.

The open systems question is whether standard-verifier-compatible threshold
ML-DSA can operate within defined communication, latency, memory, rejection,
key-management, and consensus limits for a large and changing validator set.

## Measurement Classes

Use one of these labels for each scale statement:

- `measured_real_execution`: a recorded run with real processes and measured
  resource use.
- `network_emulated_execution`: an executed protocol with stated network or
  host emulation.
- `analytical_model`: a calculation from stated formulas and assumptions.
- `research_target`: a target with no execution claim.

Do not convert a model, protocol claim, or target into an execution claim.

## Topology Decision

Full-quorum signing, rotating committees, and hierarchical designs remain
candidate topologies. Measurements must determine the practical boundary.
Committee signing is not the predetermined endpoint.
