# lattice-aggregation: earlier aggregator README (historical)

> Kept for the record. This was the repository README before the committee-signing system. It describes the earlier dealer-based MAMA aggregation runs whose evidence is in `artifacts/real-small-distributed-aggregation/`. Badges and clone URLs below point at the private repository and do not resolve. Current entry point: [`../README.md`](../README.md).

[![CI](https://github.com/exocognosis/lattice-aggregation/actions/workflows/ci.yml/badge.svg)](https://github.com/exocognosis/lattice-aggregation/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](../LICENSE)
![Status: research preview](https://img.shields.io/badge/status-research%20preview-orange)

**Can a large post-quantum validator quorum sign a block with one ordinary ML-DSA-65 signature?**

This repository studies threshold ML-DSA-65 (FIPS 204) signing for
proof-of-stake consensus. The target is one standard 3,309-byte signature,
produced by a 6,667-of-10,000 validator quorum, that an unmodified FIPS 204
verifier accepts under one epoch public key. No proof system and no new
verifier would enter the consensus-critical path. The open question is whether
a standard-verifier-compatible aggregate signature scheme can meet the
latency, bandwidth, trust, and liveness limits of a live validator set at that
scale.

> **Current status:** research artifact, overall verdict `partially_proven`.
> It is not publishable as production cryptography. A small-scale end-to-end
> run works, and you can verify it yourself. Dealerless key generation, secure
> distributed rejection sampling, quorum-scale execution, completed proofs,
> and external review are open. See [what is and is not claimed](#what-is-and-is-not-claimed).

## At a glance

| | |
| --- | --- |
| **Demonstrated** | 3 signers (3-of-4) produce one standard ML-DSA-65 signature. The signing mask is computed inside a malicious-secure, dishonest-majority MPC (MP-SPDZ MAMA) and matches FIPS 204 `ExpandMask` byte for byte across all 1,280 coefficients. Each signer uses only a custody-held key share. An independent FIPS 204 implementation (RustCrypto [`ml-dsa`](https://crates.io/crates/ml-dsa)) verifies the result. A separate run exercises the rejection loop: 3 rejected attempts, then an accepted and verified signature. In blind runs each party contributes its own secret signing randomness, so no process knows it or can predict which attempt will be accepted; those runs also produce verified signatures after natural rejections. |
| **Measured limit** | The same pipeline completed at N = 4 (28 GB total traffic) and N = 5 (55 GB), and failed at N = 6 on one 16 GiB host when the MPC exhausted OS network buffers. One dishonest-majority MPC over thousands of signers is not feasible on commodity hardware. Scale needs a different topology or protocol. |
| **Open** | Setup is trusted: a dealer generates the key, then shares it. The signing process still imports every signer's mask share, and the orchestrator sees rejected candidates, so secure distributed rejection sampling and selective-abort resistance are open. No quorum-scale run. No completed security proof. No independent external review. |

## Verify it yourself

Requires only a Rust toolchain. The first run compiles a small verifier
program; later runs take a few seconds.

```bash
git clone https://github.com/exocognosis/lattice-aggregation.git
cd lattice-aggregation
./demo/run_demo.sh
```

```text
public key   : 1952 bytes
signature    : 3309 bytes
signature valid          : true
tampered message rejected : true
PASS: a third party library accepts this threshold-produced ML-DSA-65 signature.
```

The demo verifies the signature from a committed real run
([`artifacts/real-small-distributed-aggregation/latest/`](../artifacts/real-small-distributed-aggregation/latest/manifest.json))
with third-party code, and checks that a tampered message is rejected, so a
verifier stub that always returns true cannot pass. To regenerate the
signature live through the MPC, run `./demo/run_demo.sh --full` (this needs a
built MP-SPDZ; see [demo/README.md](../demo/README.md)).

## The problem

BLS signatures aggregate; ML-DSA signatures do not. A post-quantum chain that
keeps one ML-DSA-65 signature per validator carries about 33 MB of signatures
per block at 10,000 validators (10,000 × 3,309 bytes). One BLS aggregate is
96 bytes. There are three broad responses:

1. **Carry all N signatures.** Bandwidth and state grow as `O(N)`.
2. **Prove them.** Aggregate hash-based or lattice signatures with a succinct
   proof (for example, hash-based multi-signatures with SNARK aggregation, or
   LaBRADOR-based Falcon aggregation). This puts a proof system in the
   consensus verification path.
3. **Threshold-sign.** The quorum jointly emits one ordinary signature under
   one epoch key. Verification is `O(1)` in the validator count and uses the
   standard FIPS 204 code that light clients, bridges, and hardware wallets
   already ship.

This project studies route 3, with the constraint that the output is a
standard ML-DSA-65 signature.

## Why this is hard

ML-DSA is a Fiat-Shamir-with-aborts signature. The signer samples a mask `y`
with `ExpandMask` (coefficients in `[-γ1+1, γ1]`, `γ1 = 2^19` for ML-DSA-65),
computes `w1 = HighBits(A·y)` and the challenge `c = SampleInBall(H(μ ‖ w1))`,
and sets `z = y + c·s1`. It rejects and retries unless `z` and the low bits of
`w - c·s2` fall inside fixed bounds (about 5.1 attempts on average for
ML-DSA-65). The verifier recomputes `c` and checks the same bound on `z`.

Distributing this breaks in specific places. The repository tracks each one as
a term in the **Epsilon Residual Ledger**:

| Obstacle | Why it breaks | Term |
| --- | --- | --- |
| Mask distribution | A sum of per-signer uniform masks is not uniform. At full width it overflows `γ1` and the standard verifier rejects. At reduced width it no longer matches the distribution the ML-DSA security proof relies on. A negative test pins this. | `ε_mask` |
| Rejection sampling | A rejected `z` leaks information about `s1`. The accept/reject decision must be made without revealing rejected candidates. | `ε_rej` |
| Selective abort | A signer who learns the outcome early can abort to bias which signatures are accepted. | `ε_withhold` |
| Partial soundness | Each signer's contribution must be checkable without a per-signer signature and without leaking its share. | `ε_contrib` |
| Unforgeability | Every accepted aggregate must reduce to a forgery of base ML-DSA or a named threshold assumption. | `ε_classify` |
| Dealerless short keys | Summing short key contributions from `d` parties gives coefficients in `[-dη, dη]`, outside the FIPS 204 bound `η = 4`. A valid key with no dealer needs key generation inside MPC. A committed test pins the overflow. | precondition |

## Where this sits in the research

Threshold ML-DSA is an active research and standardization area. NIST's
[first call for multi-party threshold schemes](https://csrc.nist.gov/pubs/ir/8214/c/final)
(IR 8214C, final January 2026) lists ML-DSA signing as subcategory N1.4 and
defines party-size classes: small (4 to 8), medium (9 to 64), large (65 to
1,024), and enormous (more than 1,024). A 6,667-signer quorum is in the
enormous class.

Published constructions take one of two routes. Some change the signature
scheme so it thresholds cleanly and give up standard verification. Others keep
the standard verifier and pay for it in rounds, party count, or trust.

| Work | Unmodified ML-DSA verifier accepts? | Parties and adversary | Key setup |
| --- | --- | --- | --- |
| Threshold Raccoon ([del Pino et al., EUROCRYPT 2024](https://eprint.iacr.org/2024/184)) | No (Raccoon, about 13 KiB) | Up to 1,024; 3 rounds | Trusted key generation |
| Ringtail ([Boschini et al., IEEE S&P 2025](https://eprint.iacr.org/2024/1113)) | No (LWE scheme, 13.4 KB) | Up to 1,024; 2 rounds | Trusted dealer |
| Hermine ([Borin et al., ASIACRYPT 2026](https://eprint.iacr.org/2026/419)) | No (Raccoon-based, 11 KB) | Up to 64; identifiable aborts; proactive security | See paper |
| Trilithium ([Dufka et al., ESORICS 2026](https://eprint.iacr.org/2025/675)) | Yes | 2 parties; UC-secure | Trusted correlated-randomness provider |
| Efficient Threshold ML-DSA ([Celi et al., USENIX Security 2026](https://eprint.iacr.org/2026/013)) | Yes | Up to 6; dishonest majority; 3 rounds | DKG, or sharing an existing key |
| Quorus ([Bienstock et al., USENIX Security 2026](https://eprint.iacr.org/2025/1163)) | Yes | Benchmarked to 63; honest majority; UC-secure | Key generation inside MPC |
| THED ([Park, Passelègue, Stehlé, ACM CCS 2026](https://eprint.iacr.org/2026/638)) | Yes | Arbitrary t and n (reported to 128 decryptors); passive security; threshold FHE | Trusted dealer in the main description |
| **This repository** | **Yes** (checked with RustCrypto `ml-dsa`) | 3 signers end to end, 5 measured; dishonest majority (MP-SPDZ MAMA) | Trusted dealer (open problem) |

Several standard-verifier schemes change the signing algorithm itself. They
produce signatures that the standard verifier accepts, but their signing
distribution is not the FIPS 204 one; NIST calls such schemes
"interchangeable". Proposals in this space need scrutiny. TALUS
([arXiv 2603.22109](https://arxiv.org/abs/2603.22109)), a FIPS-204-exact
threshold proposal, has two published key-recovery attacks
([ePrint 2026/1386](https://eprint.iacr.org/2026/1386),
[ePrint 2026/1668](https://eprint.iacr.org/2026/1668)).

The proof-based alternative is moving in parallel. Ethereum's
[post-quantum plan](https://pq.ethereum.org) uses hash-based signatures
([Drake et al., 2025](https://eprint.iacr.org/2025/055)) with SNARK
aggregation. LaBRADOR aggregation of 10,000 Falcon signatures gives a proof of
about 74 KB that takes about 2.65 s to verify
([ethresear.ch, 2025](https://ethresear.ch/t/lattice-based-signature-aggregation/22282)).
New aggregatable lattice schemes for validators are also appearing
([Boneh, Chen, Datta, 2026](https://eprint.iacr.org/2026/2121)); they are not
ML-DSA.

**What this repository adds.** It does not propose a new threshold signature
scheme. Its contributions are engineering and evaluation:

- **Exact FIPS 204 signing distribution under a dishonest-majority MPC.** The
  signing mask is computed inside MP-SPDZ MAMA and matches FIPS 204
  `ExpandMask` byte for byte, including across rejected attempts. The output
  is not an interchangeable variant. Dishonest majority matches the threshold
  semantics: in a 6,667-of-10,000 scheme, up to 6,666 of the 6,667 signers may
  be corrupt, which an honest-majority MPC does not tolerate.
- **The measured cost of that choice**, including the point where it fails on
  commodity hardware. Real measurements, extrapolations, and targets are kept
  apart ([measurement classes](../docs/cryptography/related-work-scaling.md)).
- **An open, independently verifiable implementation**, end to end, to a
  signature that third-party FIPS 204 code accepts.
- **Both sides of the core trade-off, built and deliberately kept apart**
  ([architecture record](../docs/cryptography/threshold-stack-architecture.md)).
  Stack A is distributed with no single key holder and cannot yet emit a
  standard signature. Stack B, the coordinator-assisted compatibility baseline,
  emits standard signatures and relies on coordinator trust. Negative tests pin
  why each misses the other's goal.
- **A fail-closed claim discipline.** Five hypothesis criteria, executable
  evidence gates, a [claims matrix](../docs/cryptography/claims-matrix.md), a
  machine-readable [publication evidence state](../docs/cryptography/publication-evidence-state.json)
  with a prohibited-claims list, and tests that fail when public documents
  overstate the evidence.
- **Consensus-scale framing.** The research plan covers what a validator set
  needs beyond one signature: epoch key generation, refresh, validator churn,
  abort attribution, and a [staged comparison](../docs/benchmarks/threshold-mldsa-scaling-plan.md)
  of full-quorum, rotating-committee, and hierarchical topologies.

Detailed notes, sources, and the scale-claim rules are in
[related-work-scaling.md](../docs/cryptography/related-work-scaling.md).

## How the demonstrated pipeline works

```mermaid
flowchart LR
    subgraph SETUP["Setup: trusted today"]
        D["Dealer runs FIPS 204 KeyGen"] -->|"Shamir shares of s1, s2"| K["Per-signer custody handles<br/>(non-exportable)"]
        D --> PK["Public key pk<br/>1,952 bytes"]
    end
    subgraph SIGN["Signing session, per attempt κ"]
        M["MP-SPDZ MAMA MPC<br/>FIPS 204 ExpandMask"] -->|"additive share y_i"| S["Signer i"]
        K --> S
        S -->|"w_i = A·y_i"| C["w = Σ w_i<br/>c = SampleInBall(H(μ ‖ HighBits(w)))"]
        C -->|"c"| S
        S -->|"z_i = y_i + c·λ_i·s1_i"| Z["z = Σ z_i<br/>norm and hint checks"]
        Z -->|"reject: fresh single-use mask"| M
    end
    Z -->|"accept"| SIG["One ML-DSA-65 signature<br/>3,309 bytes"]
    SIG --> V["Unmodified FIPS 204 verifier<br/>(RustCrypto ml-dsa)"]
    PK --> V
```

The MPC circuit computes `ExpandMask` without opening its seed or the mask and
gives each signer one additive share of `y`. In this harness that is a
property of the circuit, not yet of the deployment. Three parts are trusted
today, and they are the main open work:

- The trusted setup deals the key, including the seed `K` that the MPC
  hashes. In audit runs it also knows `rnd`, so it could compute the mask.
  Blind runs remove that: each party contributes its own secret `rnd`.
- One process drives every signer and imports every mask share. Separation
  between signers is enforced by API boundaries (non-exportable custody
  handles), not by separate machines.
- The norm and hint checks run in the clear, including on rejected candidates.

## What is and is not claimed

| Statement | Status |
| --- | --- |
| Several signers produce one standard 3,309-byte ML-DSA-65 signature that third-party FIPS 204 code accepts | Demonstrated at small scale |
| The signing mask is generated inside a malicious-secure MPC, byte-exact to FIPS 204 `ExpandMask` | Demonstrated at small scale |
| No single party ever holds the signing key | **Not claimed.** Setup is dealt-then-shared; `no_single_secret_signing_path` is hard-coded `false` |
| Secure distributed rejection sampling; selective-abort resistance | **Not claimed.** The committed demo run had zero rejected attempts; the orchestrator sees rejected candidates |
| Operation at 6,667-of-10,000 | **Not claimed.** Research target |
| A security proof for the threshold construction | **Not claimed.** Three foundation lemmas are proved in the [whitepaper](../docs/whitepaper/ML-DSA_Lattice_Aggregator_v0.2.0.pdf); the theorem is open |
| Independent external cryptographic review or security audit | **Not done** |

The [publication evidence state](../docs/cryptography/publication-evidence-state.json)
records these boundaries in machine-readable form, and
[`tests/publication_claims_manifest.rs`](../tests/publication_claims_manifest.rs)
fails if public documents drift from them.

## Current Hypothesis Status

Overall verdict: **`partially_proven`**. Every criterion is `partially_met`.
None is closed.

| Criterion | Guards | What exists | Main open item |
| --- | --- | --- | --- |
| `ε_mask` | Aggregate mask distribution | Exact `ExpandMask` inside MPC at small N; [exactness lemma](../docs/cryptography/exact-mpc-mask-equivalence.md) (distribution identical to FIPS 204); blind runs with party-contributed `rnd` | Mask secrecy from the signing process; dealerless `K`; scale; external review |
| `ε_rej` | Rejection-sampling equivalence | Standard-verifier recomputation; live rejection loop | Rejection decisions without revealing rejected candidates |
| `ε_withhold` | Selective abort and retry bias | Single-use mask ledger; retry accounting | Output-delivery discipline; abort-leakage bound |
| `ε_contrib` | Partial contribution soundness | Local partial-validity gate (Stack B); BDLOP well-formedness proofs (Stack A) | Hiding, zero-knowledge validity enforced on the full signing path |
| `ε_classify` | Unauthorized aggregates reduce to forgery | Reduction-case manifest | Threshold EUF-CMA reduction |

The assessment is reproducible:

```bash
python3 scripts/assess_lattice_hypothesis.py --out artifacts/hypothesis/latest --offline
```

Results: [assessment.md](../artifacts/hypothesis/latest/assessment.md) ·
[closure dashboard](../artifacts/hypothesis/latest/closure-dashboard.md) ·
[per-criterion evidence](../docs/cryptography/README.md).

## Repository map

| Path | Contents |
| --- | --- |
| [`src/backend/`](../src/backend/) | Stack B, the compatibility baseline (feature `raw-real-mldsa`). From-scratch FIPS 204 KeyGen and Sign with a FIPS-ordered NTT (public key byte-equal to the `ml-dsa` crate), custody-handle signer, and MPC mask import. |
| [`src/crypto/`](../src/crypto/), [`src/low_level/`](../src/low_level/) | Stack A, the distributed research track (default features). `R_q` arithmetic and NTT, BDLOP commitments with proofs of short opening, hiding VSS, multi-dealer DKG with public fault evidence, distributed nonce, ML-DSA primitives. |
| [`mpc/`](../mpc/Programs/Source/) | MP-SPDZ circuit that computes FIPS 204 `ExpandMask` under MPC. |
| [`src/production/`](../src/production/) | Typed evidence gates for the five criteria. |
| `src/protocol.rs`, `src/transcript.rs` | Type-state protocol with deterministic transcripts and commitment-before-challenge enforcement. The default backend is a simulation used for protocol tests. |
| [`demo/`](../demo/) | One-command verification demo. |
| [`artifacts/`](../artifacts/) | Committed evidence: real runs, [scaling measurements](../artifacts/real-small-distributed-aggregation/scaling/summary.md), and the hypothesis assessment. |
| [`docs/cryptography/`](../docs/cryptography/README.md) | Proof notes, claim boundaries, and architecture decisions. |
| `scripts/`, `script_tests/` | Assessment, capture, and campaign tooling (Python) and its tests. |

## Build and test

The Rust toolchain is pinned in `rust-toolchain.toml`. CI runs:

```bash
cargo fmt --all -- --check
cargo clippy --all-targets --all-features -- -D warnings
cargo test --all-features
python3 -m unittest discover -s script_tests -p 'test_*.py'
```

## Key documents

For reviewers:

- [Cryptographic Claims Matrix](../docs/cryptography/claims-matrix.md): every claim, its evidence, and what it may not be used to say.
- [Two-Stack Architecture](../docs/cryptography/threshold-stack-architecture.md): why the distributed and standard-valid tracks are kept separate.
- [Exact Distributed ExpandMask MPC](../docs/cryptography/exact-distributed-expandmask-mpc.md) and [Dealerless Short-Key Routes](../docs/cryptography/dealerless-short-key-routes.md): the two hardest open problems.
- [Epsilon Mask Fork Decision](../docs/cryptography/epsilon-mask-fork-decision.md): the ratified research direction.
- [Related Work and Scaling Claim Boundary](../docs/cryptography/related-work-scaling.md) and [Scaling Experiment Plan](../docs/benchmarks/threshold-mldsa-scaling-plan.md).
- [Formal Security Theorem](../docs/cryptography/formal-security-theorem.md) and [Algebraic Correctness Lemmas](../docs/cryptography/correctness-lemmas.md).
- [Technical whitepaper v0.2.0 (PDF)](../docs/whitepaper/ML-DSA_Lattice_Aggregator_v0.2.0.pdf): problem formalization, the proved lemmas, and the Epsilon Residual Ledger. It predates the MPC and custody work.

For program staff and partners:

- [Review classification](../docs/reviews/README.md).

## Implementation Targets

In priority order, following the [ratified `ε_mask` direction](../docs/cryptography/epsilon-mask-fork-decision.md):

1. **Dealerless short-key generation.** Run ML-DSA KeyGen inside MPC with secret-shared rejection sampling, so no party ever holds `(s1, s2)`.
2. **Secure distributed rejection.** Compute the accept/reject decision inside the MPC so rejected candidates are never opened.
3. **Scaling evidence.** Staged runs at 8 to 64 parties on isolated hosts, network emulation, then a topology decision among full-quorum, rotating-committee, and hierarchical designs.
4. **Proofs.** Close the Epsilon Residual Ledger terms and a threshold EUF-CMA reduction to base ML-DSA.
5. **Independent external cryptographic review** of the MPC circuit, the custody boundary, and the proofs.

## Contributing, security, and citation

Cryptographic review is especially welcome on `ε_mask`, `ε_rej`, the MPC
circuit, and the custody boundary. See [CONTRIBUTING.md](../CONTRIBUTING.md) and
[SECURITY.md](../SECURITY.md). To cite this work, use [CITATION.cff](../../CITATION.cff)
(GitHub shows a "Cite this repository" button).

## License

MIT. Maintained by Rick Glenn ([`exocognosis`](https://github.com/exocognosis),
rick@dytallix.com). See [AUTHORS.md](../AUTHORS.md).
