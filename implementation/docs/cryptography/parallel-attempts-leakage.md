# Parallel signing attempts: what a batch opens

Status: argument sketch, not a proof. Date: 2026-10-16. Applies to
`--parallel S` (S > 1) in `scripts/committee_signing/run_committee_signing.py`
and the `S > 1` branches of `mpc/Programs/Source/mldsa65_sign_attempt.mpc`.

## What is opened

Sequential signing (S = 1) opens, for each attempt up to the first accepted
one, its challenge seed `c~` and its accept bit, then `z` and `h` of the
accepted attempt.

A batch of S attempts opens:

1. the S challenge seeds `c~_0 … c~_{S-1}`, because phase b needs the public
   challenges `c = SampleInBall(c~)`;
2. the 1-based index of the first accepted attempt, or 0 if none is accepted.
   It is computed inside the MPC as `first_s = accept_s · ∏_{j<s} (1 − accept_j)`;
3. `z` and `h` of that attempt only, selected inside the MPC by the one-hot
   vector `first`.

The accept bits of the individual attempts are never opened.

## Comparison with sequential signing

| Attempt in the batch | Sequential opens | A batch opens |
|---|---|---|
| Before the first accepted one | `c~`, accept = 0 | `c~`; rejection is implied by the index |
| The first accepted one | `c~`, accept = 1, `z`, `h` | the same |
| After it (computed, then discarded) | nothing; never computed | **`c~` only** |
| Every attempt of a batch with no acceptance | `c~`, accept = 0 | `c~`; index 0 |

The batch count and the index determine the attempt count κ exactly, as for a
sequential signer. The only difference is the extra row: the `c~` of up to
S − 1 attempts after the accepted one.

## Why the extra challenge seeds should be simulatable (sketch)

- **Fresh inputs.** An attempt after the accepted one has a fresh mask `y`,
  independent of every other attempt. Its seed is
  `c~ = H(μ ‖ w1Encode(w1))` with `w1 = HighBits(A·y)`.
- **A uniform output.** In the random-oracle model, `H` outputs a uniform
  string on every input the adversary has not queried. The custody-tree paper's
  min-entropy lemma for the commitment (`lem:minent`) bounds the probability
  that the adversary has queried `μ ‖ w1Encode(w1)`. That lemma is the step the
  paper's `thm:rej` uses for rejected attempts.
- **A simple simulator.** It can therefore output a uniform 48-byte string for
  each extra seed, without the key and without any accept bit. This is less
  than a rejected attempt reveals, since the rejected attempt also reveals its
  accept bit.

What has to be checked to turn this into a proof:

- **Extend `thm:rej` to these attempts.** They are not conditioned on
  rejection; they are unconditioned fresh attempts whose outcome is hidden. The
  ROM argument should be simpler, but the simulator's handling of the oracle
  must be re-checked when S seeds are produced together.
- **Classical ROM only.** As for `thm:rej`, the quantum ROM is open (the
  paper's R2).
- **The Lean model does not cover this.** `formal/lean/LatticeAggregator/ExactMPC.lean`
  models outputs `(σ, κ)` only. It covers neither the sequential `c~` openings
  nor these.

## Costs (measured 2026-10-16, n = 3, audit mode, one Apple M3 host)

| S | Phase-a compile rounds | Rounds per batch (a + b, runtime) | MB per party per batch | Phase-a compile peak memory footprint |
|---|---|---|---|---|
| 1 | 1,049 | 2,322 | 45.8 | 8.7 GB |
| 2 | 1,049 | 2,413 | 90.9 | 17.5 GB |
| 4 | 1,049 | 2,592 | 181.1 | 34.6 GB |
| 8 | — | — | — | not run: ~70 GB projected |

- **Rounds stay flat** in the compiled program. At runtime they rise by about
  4% per doubling of S, probably from preprocessing chunking (`-b 100000`).
- **Traffic grows by S**, as expected.
- **Compile memory also grows by S.** The interleaved Keccak layout keeps the
  compile-time round count constant, but not the compiler's memory.
- **macOS RSS is misleading here.** The resident set size reported by
  `/usr/bin/time -l` stays near 7 GB for every S, because macOS compresses and
  swaps the rest. The table uses the "peak memory footprint" line instead.
- **Consequences.** S = 4 is the practical limit on a 16 GB host. Larger S
  needs a large-memory machine for the one-time compile; the compiled programs
  can then be copied to the parties (`--reuse-compiled`, `hosts.py`).
