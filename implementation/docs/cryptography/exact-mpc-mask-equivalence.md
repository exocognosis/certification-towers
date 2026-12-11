# Exact MPC Mask Equivalence

Status: internal proof note for Criterion 1 (`aggregate_mask_distribution`).
Date: 2026-09-28. Review class: internal automated analysis (see
[`../reviews/README.md`](../reviews/README.md)). It has not had independent
external cryptographic review. It does not set `claims_epsilon_mask_closed`,
and Criterion 1 stays `partially_met`.

## Scope

This note covers the exact-mask route: the FIPS 204 `ExpandMask` computation
runs inside a multiparty computation, and the MPC gives each signer one
additive share of the mask. The circuit is
[`mpc/Programs/Source/mldsa65_expandmask.mpc`](../../mpc/Programs/Source/mldsa65_expandmask.mpc).
The runtime is MP-SPDZ `mama-party.x`, which provides malicious security with
abort against a dishonest majority.

The note proves one thing: on this route, the joint mask is exactly the
FIPS 204 mask. That makes the mask-distribution residual `ε_mask` zero under
the stated assumptions. The note does not establish mask secrecy, rejection
leakage bounds, dealerless key generation, or quorum-scale execution. Those
are listed under [What this note does not establish](#what-this-note-does-not-establish).

It does not cover Stack A's summed-mask nonce (`src/crypto/distributed_nonce.rs`).
That path stays `ε_mask`-open, and a negative test pins it.

## Setting

Parameters are ML-DSA-65: `q = 8380417`, `ℓ = 5`, `γ1 = 2^19`, `N = 256`.
`H` is SHAKE256.

In FIPS 204, `ML-DSA.Sign_internal` (Algorithm 7) computes
`ρ'' = H(K ‖ rnd ‖ μ, 64)` once per signing call. Attempt number `j = 0, 1, …`
uses `κ = ℓ·j` and the mask `y = ExpandMask(ρ'', κ)` (Algorithm 34). For each
`r` in `0 … ℓ-1`, `ExpandMask` sets
`y[r] = BitUnpack(H(ρ'' ‖ IntegerToBytes(κ + r, 2), 640), γ1 - 1, γ1)`. Each
coefficient is `γ1 - v` for a 20-bit little-endian value `v`.

Write `M(K, rnd, μ, κ)` for this function, `M: {0,1}^256 × {0,1}^256 ×
{0,1}^512 × [0, 2^16) → R_q^ℓ`.

The MPC functionality `F_mask` for a signing set `S` of `n ≥ 2` signers:

- Private inputs: each signer `i` inputs byte strings `K_i` and `rnd_i` of 32
  bytes each. Signer 0 also inputs the public 64-byte `μ`. `κ` is a public
  compile-time parameter.
- Computation: `K = ⊕_i K_i`, `rnd = ⊕_i rnd_i`, and `y = M(K, rnd, μ, κ)`, on
  secret bits.
- Output: for every coefficient `y_c`, the MPC samples `n - 1` uniform field
  elements `m_1, …, m_{n-1}` and reveals `m_i` to signer `i` for
  `i < n - 1`. It reveals `y_c - Σ m_i` to the last signer. Nothing else is
  opened.

## Lemmas

**Lemma EM-1 (exactness).** Assume the circuit implements `F_mask` (assumption
A2) and the MPC is correct (A1). Then for all `K_i`, `rnd_i`, `μ`, and `κ`,
either every signer receives `⊥`, or the output shares satisfy

`Σ_i y_{i,c} ≡ M(⊕K_i, ⊕rnd_i, μ, κ)_c  (mod q)` for every coefficient `c`.

*Proof.* A1 gives either the ideal output or abort. The ideal output of
`F_mask` is an additive sharing of `M(K, rnd, μ, κ)`, and the shares sum to
the shared value by construction: `Σ_{i<n-1} m_i + (y_c - Σ m_i) = y_c`.
A2 identifies the circuit with `F_mask`. ∎

**Lemma EM-2 (distribution).** Fix `K` and `μ`. Suppose at least one signer's
`rnd_i` is uniform on `{0,1}^256` and independent of the other signers' inputs
(A4). Then the joint masks of every attempt,
`(Σ_i y_i^(κ))_{κ = 0, ℓ, 2ℓ, …}`, have exactly the distribution of the masks
of centralized hedged FIPS 204 signing with the same `K` and `μ`.
Consequently, the Rényi divergence of every order `α > 1` between the
threshold and centralized mask distributions is exactly 1 (its logarithm is
0), and `ε_mask = 0`.

*Proof.* By Lemma EM-1, the joint mask sequence is `g(rnd)`, where
`g(r) = (M(K, r, μ, κ))_κ`. Centralized hedged signing uses the same `g`,
evaluated at a uniform `rnd`. Under A4, `rnd = ⊕_i rnd_i` is uniform: XOR
with a uniform value independent of the rest of the XOR is uniform.
Independence of the adversary's inputs from honest inputs is the
input-independence property of the MPC under A1. Two pushforwards of the same
distribution through the same function are the same distribution. Rényi
divergence between identical distributions is 1. ∎

The deterministic FIPS 204 variant (`rnd = 0`) is covered by Lemma EM-1
directly: the joint mask then equals the deterministic signer's mask.

**Lemma EM-3 (share privacy).** Any `n - 1` of the output shares of a
coefficient are jointly uniform and independent of `y_c`.

*Proof.* The first `n - 1` shares are the independent uniform `m_i`. Any
`n - 1`-subset that includes the last share `y_c - Σ m_i` omits some `m_j`.
That `m_j` is uniform and independent of the subset, so it acts as a one-time
pad on the last share. ∎

EM-3 is about what a coalition missing one signer learns from mask *outputs*.
It is not a statement about the whole signing protocol; see below.

## Assumptions

- **A1: MPC correctness and input independence.** MAMA gives security with
  abort against a malicious, dishonest-majority adversary. The committed runs
  use statistical security parameter `S = 40`, so a cheating party can force
  an incorrect output with probability at most about `2^-40` per run. That
  term belongs to the MPC-security budget, not to `ε_mask`. Reference:
  MP-SPDZ documentation for `mama-party.x`.
- **A2: circuit correctness.** The circuit implements FIPS 202 SHAKE256
  (Keccak-f[1600], pad10*1 with domain bits `0x1F`) and FIPS 204 `ExpandMask`
  for the single-absorb-block profile used here. `K ‖ rnd ‖ μ` is 128 bytes and
  `ρ'' ‖ κ` is 66 bytes, both below the 136-byte rate. The correspondence is:

  | FIPS 204 / FIPS 202 step | Circuit |
  | --- | --- |
  | `ρ'' = H(K ‖ rnd ‖ μ, 64)` | `rhopp = shake256(key + rnd + mu, 64)` |
  | `IntegerToBytes(κ + r, 2)`, little-endian | `nonce_bytes = [nonce & 0xFF, nonce >> 8]` |
  | `H(ρ'' ‖ nonce, 640)` | `shake256(rhopp + nonce_bytes, packed_bytes)` with 5 squeeze blocks |
  | `BytesToBits`, least significant bit first | `public_byte` and `packed_bits` bit order |
  | `BitUnpack(·, γ1 - 1, γ1)`: coefficient `γ1 - v` | `sint(GAMMA1) - encoded` |

  Evidence for A2 is test-based, not a proof for all inputs; see the table
  below. A full proof of A2 would need a structural review of the circuit
  against FIPS 202 and FIPS 204, or a mechanized equivalence check.
- **A3: output sharing.** The masks `m_i` come from the MPC's `sint.get_random()`.
  They are uniform unless every party is corrupt.
- **A4: one honest randomness contribution.** At least one signer contributes a
  uniform, secret `rnd_i`. The runner has two modes:
  - *Audit mode* uses a known `rnd`, so every attempt can be compared byte for
    byte with the FIPS 204 oracle. Audit runs do not satisfy A4; for them,
    Lemma EM-1 applies with that fixed `rnd`.
  - *Blind mode* (`--rnd-mode party-contributed`) satisfies A4. The dealer's
    `rnd` shares XOR to zero. Each signer XORs 32 fresh random bytes into its
    own share with [`scripts/contribute_party_rnd.py`](../../scripts/contribute_party_rnd.py),
    and reuses them for every attempt of the session, as FIPS 204 requires.
    Neither the dealer nor the orchestrator generates, reads, or records
    `rnd` or `ρ''`, so no process can predict which attempt will be accepted.
    Blind attempts cannot be compared with the oracle; the circuit's
    exactness rests on the audited runs of the same circuit. On a single
    host, the separation between signers is by process and code path, not by
    machine.

## Evidence

Every committed attempt matched the FIPS 204 reference byte for byte across
all 1,280 mask coefficients. Each run's party logs were clean (no abort and no
MAC failure). Every accepted signature passed the independent RustCrypto
`ml-dsa` verifier.

| Run | Signers | Attempts (`κ`) checked | Rejected attempts | Manifest |
| --- | --- | --- | --- | --- |
| Committed demo | 3 | 0 | 0 | [`latest/manifest.json`](../../artifacts/real-small-distributed-aggregation/latest/manifest.json) |
| Rejection loop | 3 | 0, 5, 10, 15 | 3 | [`rejection-loop/manifest.json`](../../artifacts/real-small-distributed-aggregation/rejection-loop/manifest.json) |
| Scaling | 4 | 0 | 0 | [`scaling-n4/manifest.json`](../../artifacts/real-small-distributed-aggregation/scaling-n4/manifest.json) |
| Scaling | 5 | 0 | 0 | [`scaling-n5/manifest.json`](../../artifacts/real-small-distributed-aggregation/scaling-n5/manifest.json) |

In total that is 7 attempts and 8,960 coefficients. The N = 6 run aborted
without output
([`scaling-n6/manifest.json`](../../artifacts/real-small-distributed-aggregation/scaling-n6/manifest.json)).
Security with abort permits that outcome; it is a resource limit, not a
correctness failure.

### Blind runs (assumption A4 exercised)

These sessions used party-contributed `rnd`: no process knew `rnd` or `ρ''`,
and the runner learned which attempt was accepted only by asking the signer
after each attempt. Byte-exact comparison is impossible here by design.
Every attempt came from a clean malicious-secure run, and every accepted
signature passed the independent RustCrypto `ml-dsa` verifier (run
`demo/verify_signature` on the artifact directory). After signing, the runner
deleted every file from which `rnd`, the masks, or MPC state could be
recovered: party inputs, mask shares, MAC keys, OT secrets, memory dumps,
`rnd` contributions, and TLS keys.

| Session | Signers | Attempts (`κ`) | Rejected | Outcome | Manifest |
| --- | --- | --- | --- | --- | --- |
| `blind-party-rnd` | 3 | 0 | 0 | Accepted and verified | [`manifest.json`](../../artifacts/real-small-distributed-aggregation/blind-party-rnd/manifest.json) |
| `blind-party-rnd-2` | 3 | 0, 5, 10, 15 | 3 | Accepted and verified | [`manifest.json`](../../artifacts/real-small-distributed-aggregation/blind-party-rnd-2/manifest.json) |
| `blind-party-rnd-aborted` | 3 | 0 to 35 | 7 before the abort | All parties were killed (SIGKILL) at the start of the eighth attempt, before any output; the cause was not identified. The runner failed closed. | [`manifest.json`](../../artifacts/real-small-distributed-aggregation/blind-party-rnd-aborted/manifest.json) |

Across the three sessions, 12 attempts completed: 10 were rejected and 2
accepted. FIPS 204 expects about 5.1 attempts per ML-DSA-65 signature, so
this is consistent, though the sample is far too small to test the rate.

## What this note does not establish

- **Mask secrecy.** EM-2 concerns the mask *distribution*. The trusted setup
  deals `K`, and in audit mode the runner also knows `rnd`. Blind mode removes
  the runner's knowledge of `rnd`. In both modes, however, one signing process
  imports every signer's mask share after the MPC, so it can compute the joint
  mask. Removing that requires moving the signing attempt inside the MPC.
- **Rejected-attempt leakage.** The rejection checks currently run outside the
  MPC. That is a Criterion 2 and Criterion 3 obligation.
- **Dealerless keys.** `K`, `s1`, and `s2` come from a trusted dealer.
- **Scale.** Execution is measured only at 3 to 5 signers on one host.
- **External review.** This note, the circuit, and assumption A2 need
  independent external cryptographic review before any criterion is promoted.

## Effect on Criterion 1

The earlier Criterion 1 blockers asked for "a proof or protocol producing
exact ExpandMask-uniform joint masks" and for Rényi-divergence evidence. The
exact-mask route supplies that protocol, and Lemma EM-2 gives the Rényi
statement: divergence exactly 1, conditional on A1 to A4. The blind runs
exercise A4. The remaining Criterion 1 blockers are mask secrecy from the
signing process, a dealerless `K`, execution at scale, and independent
external review.
`scripts/assess_lattice_hypothesis.py` recognizes this note together with the
committed run manifests as the `exact_mpc_mask_gate`.
