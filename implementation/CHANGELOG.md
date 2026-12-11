# Changelog

All notable research-artifact packaging changes are tracked here. This project
is a research scaffold; entries describe documentation, packaging, and evidence
changes, not production cryptographic guarantees.

## Unreleased (since `v0.2.0-research-preview`)

This period moved the repository from a mostly simulated scaffold to real
lattice cryptography, and to one small-scale end-to-end run that produces a
standard ML-DSA-65 signature. No hypothesis criterion closed. The overall
verdict remains `partially_proven`.

### Added: distributed cryptography (Stack A, `src/crypto/`, `src/low_level/`)

- Ring arithmetic over `R_q = Z_q[X]/(X^256 + 1)` with an `O(N log N)` NTT, and
  CSPRNG-backed verifiable secret sharing over `R_q` (#108, #112).
- Hiding BDLOP commitments, hiding VSS, and a Fiat-Shamir-with-aborts proof of
  knowledge of a short opening, enforced by the VSS/DKG complaint rule
  (#109, #113, #114). The proof gives per-commitment relaxed well-formedness,
  not full extractability.
- ML-DSA-65 module-key structure with threshold sharing, a multi-dealer DKG
  state machine, and commit-reveal hardening with publicly verifiable
  dealer-fault evidence (#110, #111, #118).
- ML-DSA-65 signing primitives and a FROST-style distributed nonce. A negative
  test pins that plain-sum masks exceed `gamma1`, so the standard verifier
  rejects them and `epsilon_mask` stays open on this stack (#115, #116).

### Added: standard-verifier path and MPC (Stack B, `src/backend/`, `mpc/`)

- An exact FIPS 204 public-key derivation gate, and a custody-consumption
  signing seam with non-exportable share handles and a single-use mask ledger
  (#123 to #128).
- An MP-SPDZ circuit that computes FIPS 204 `ExpandMask` inside a
  malicious-secure, dishonest-majority MPC (MAMA). It matches the reference
  byte for byte across all 1,280 coefficients (#123 to #128).
- A real 3-party run: MPC mask shares, custody-held key shares, and one
  3,309-byte ML-DSA-65 signature that the independent RustCrypto `ml-dsa` crate
  verifies. Measured single-host scaling covers N = 4 and N = 5, and records
  the N = 6 failure on a 16 GiB machine (#128, #129).
- A one-command reproducible demo, `demo/run_demo.sh` (#129 to #131).
- A leakage-boundary test, `acceptance_decisions_are_computable_from_public_data`.
  Across 124 attempts, 100 of them rejected, it checks that every FIPS 204
  acceptance decision and hint vector can be recomputed from `z`, `c`, `A` and
  the full `t`, without `s1` or `s2`. From public data alone it predicts which
  attempt the real signer accepts and rebuilds the signature byte for byte.
  Dropping `t0` from `t` makes it fail. It does not show that the current
  pipeline hides rejected candidates: those checks still run in the clear.

### Added: exact-mask route toward `ε_mask` closure

- `docs/cryptography/exact-mpc-mask-equivalence.md`: Lemmas EM-1 to EM-3.
  - EM-1: the MPC output shares sum to the FIPS 204 mask.
  - EM-2: with one honest secret `rnd` contribution, the joint mask
    distribution equals centralized FIPS 204 signing (Renyi divergence
    exactly 1).
  - EM-3: any `n - 1` output shares are uniform.

  The note states its assumptions, maps the circuit to FIPS 204 step by
  step, and lists what it does not establish.
- `exact_mpc_mask_gate` in `scripts/assess_lattice_hypothesis.py`
  recognizes the exact-mask evidence and replaces stale Criterion 1 blockers
  with the actual residuals.
- Blind mode for the aggregation runner (`--rnd-mode party-contributed`).
  - Each party contributes its own secret `rnd`
    (`scripts/contribute_party_rnd.py`).
  - Attempts are discovered live, with no oracle pre-selection.
  - The Rust signer admits blind attempts through a session-bound policy
    (`blind_distributed_sign_from_custody_and_mask_outputs`).
  - Every file from which `rnd`, the masks, or MPC state could be recovered
    is deleted after signing.

### Added: evidence, analysis, and documentation

- Criterion 1 and Criterion 3 proof-substance payloads, a hypothesis outcome
  taxonomy, and a local validator-network runner with telemetry (#53 to #60).
- Fail-closed evidence gates: the 10,000-validator standard-verifier gate,
  real-threshold emission ingestion, backend emission capture, the P1
  nonce-producer pipeline, recomputation bridges, KAT/CAVP validation input
  packages, and theorem-closure readiness (#61 to #107).
- A two-stack architecture decision record, the `epsilon_mask` fork decision,
  a core-SVP estimate for the BDLOP parameters, design-space boundary
  theorems, a dealerless short-key route analysis, and a duplication
  consolidation plan (#117, #119, #123 to #128).
- Publication claim boundaries: a dated
  `docs/cryptography/publication-evidence-state.json`, a related-work and
  scaling claim boundary, a staged scaling experiment plan, a
  review-classification glossary, an IP provenance record, and
  `tests/publication_claims_manifest.rs`.
- `CITATION.cff`.

### Changed

- The README now leads with the problem, the technical obstacles, the
  literature position, and the verifiable demo.
- Profile P1 / Stack B is described as a coordinator-assisted compatibility
  baseline with a TEE/HSM trust assumption, not a production candidate.
- The demo's framing states that key setup is trusted and dealt-then-shared,
  so the committed run is not a no-single-secret architecture.
- Internal and AI-assisted reviews are classified as internal automated
  analysis, not independent external review.

### Still open

- Dealerless generation of a short (FIPS-valid) ML-DSA key; no-single-secret
  signing; secure distributed rejection sampling and selective-abort
  resistance; quorum-scale execution; completed proofs; independent external
  cryptographic review; external security audit.

## v0.2.0-research-preview - Grant Readiness + Ethereum/PQ Alignment

Research-preview milestone. This release marks the point where the grant-readiness
materials, Ethereum/post-quantum alignment, and reproducible evidence boundaries
are in place. It is a documentation and packaging milestone only; no hypothesis
criterion is closed and the artifact is not production-ready.

### Added

- Grant-readiness materials: one-page executive summary (`docs/grant/one-pager.md`),
  `.github/FUNDING.yml`, `AUTHORS.md`, a top-level "Grant & Collaboration" section,
  and status badges in the README.
- "Alignment with Ethereum Post-Quantum Priorities" README section positioning the
  work as complementary to the hash-based + SNARK aggregation path, with a
  conservative, research-stage framing.
- "Path to Full Hypothesis Closure" README subsection mapping each of the five
  hypothesis criteria to concrete next steps, effort estimate, open obligations,
  and controlling evidence docs.
- Mermaid protocol-flow diagram with marked security boundaries in the README and
  a standalone `docs/assets/protocol-flow.md` mapping each Epsilon Residual Ledger
  boundary to its closure criterion and evidence docs.
- Release Tag readiness confirmation for `v0.2.0-research-preview` with the
  canonical tagging commands.

### Pre-Tag Verification (on the release commit)

The `v0.2.0-research-preview` tag is created only after this work merges to
`main`; the checks below pass on the release commit and are the gate for tagging:

- `cargo fmt --all -- --check`, `cargo clippy --all-targets --all-features -- -D warnings`,
  and `cargo test --all-features` (including the documentation manifest tests) pass.
- `python3 -m unittest script_tests.test_assess_lattice_hypothesis` passes, and
  `scripts/assess_lattice_hypothesis.py` reports `partially_proven` with all five
  criteria `partially_met`.

### Still Open (unchanged by this release)

- No hypothesis criterion is fully proven; no production threshold backend is
  selected; no side-channel audit, FIPS/CAVP validation, or external cryptographic
  review is complete.

## v0.1.0

Historical protocol-conformance tag.
