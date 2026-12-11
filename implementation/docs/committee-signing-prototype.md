# Committee signing prototype: a whole ML-DSA-65 attempt inside an honest-majority MPC

**Status:** research prototype.
- **Security model:** semi-honest honest majority (MP-SPDZ ATLAS). A version
  secure with abort against a malicious minority, `malicious-atlas-party.x`,
  signs at n = 3 to 63 on one host, for 4% more rounds and under 4% more
  traffic. Input values are trusted, and it has had no outside review.
- **Key setup:** generated inside the MPC with no dealer (`--dealerless`), or
  from a trusted dealer, either directly or through a simulated handover from a
  set of dealers that the committee checks inside the MPC.
- **Scale:** measured with up to 63 parties, all on one host.
- **Not a production path.** `no_single_secret_signing_path` stays `false`.

## What it does

A committee of n parties computes one standard ML-DSA-65 signature. The whole
signing attempt, including the accept/reject decision, runs inside the MPC.
The only values that leave the MPC are:

- per attempt: the 48-byte challenge seed `c~` and the accept bit;
- for the accepted attempt only: `z` and the hint vector `h`.

The mask `y`, the commitment `w`, `w1`, the low bits, and every value of a
rejected attempt stay secret-shared. The signature is 3,309 bytes. It is
checked by the RustCrypto `ml-dsa` verifier and by the Python reference.

This differs from `docs/cryptography/distributed-mask-mpc-feasibility.md`,
which commit-reveals `w1`. The prototype does not open `w1`.

## Components

| File | Role |
| --- | --- |
| `mpc/Programs/Source/mldsa65_sign_attempt.mpc` | The MPC program, compiled once per phase: `key` or `handover`, then `a`, `b` |
| `scripts/committee_signing/handover.py` | Dealer model for the handover: Shamir sharing to dealers, resharing, corrupt-dealer scenarios |
| `scripts/committee_signing/run_committee_signing.py` | Orchestrator: deals the key, runs the attempts, packs and verifies the signature |
| `scripts/committee_signing/mldsa65_ref.py` | Pure-Python FIPS 204 reference; the test oracle and source of public inputs |
| `scripts/committee_signing/check_decompose_formula.py` | Exhaustive check of the in-MPC `Decompose` formula over all of Z_q |
| `src/bin/committee_signing_reference.rs` | Rust CLI: dealer keygen, reference signing, RustCrypto verification |
| `script_tests/test_committee_signing_prototype.py` | Static transcript audit with mutation tests, and reference cross-checks |
| `mpc/mp-spdz-malicious-atlas/` | MP-SPDZ extension: `malicious-atlas-party.x`, ATLAS with a product check over F_q[X]/(X^6 - 7) and consistency-checked openings |
| `scripts/committee_signing/dzk_model.py` | Reference model of that check, with its tests in `script_tests/test_committee_malicious_model.py` |
| `scripts/committee_signing/malicious_injection.py` | Error-injection runs: one party deviates, and the others must abort in time |
| `scripts/committee_signing/hosts.py`, `hosts.example.json` | Places the parties on several hosts (`--hosts`); tested with several local directories |
| `scripts/committee_signing/latency/` | Measures what one MPC round costs under a one-way network delay |
| `scripts/desktop/` | One-line installer and a resumable sweep over n = 63 to 511 on one Linux or macOS host |
| `docs/cryptography/malicious-committee-security.md` | Security argument for `malicious-atlas-party.x`: lemmas, theorem sketch, error bounds, assumptions |

## Protocol

1. **Key (`key`).** The dealer splits `s1` and `s2` into n additive shares,
   one input file per party. The MPC sums them and stores `NTT(s1)` and
   `NTT(s2)` as secret shares in each party's MP-SPDZ persistence file.
2. **Attempt, phase `a`.**
   - **Mask.** Sample `y` inside the MPC. Each coefficient is 20 random bits
     minus (γ1 − 1), which is uniform on (−γ1, γ1], the FIPS 204 range.
   - **Commitment.** Compute `w = A·y` with a local NTT.
   - **High bits.** Compute `w1 = HighBits(w)` from an exact bit decomposition.
   - **Challenge seed.** Compute `c~ = SHAKE256(μ ‖ w1Encode(w1))`: 832 bytes,
     7 Keccak-f[1600] calls, evaluated on secret bits.
   - **Opening.** Open `c~`.
3. **Between the phases.** The orchestrator computes the public
   `c = SampleInBall(c~)`, `NTT(c)` and `c·t0`.
4. **Attempt, phase `b`.**
   - **Response.** Compute `z = y + c·s1`.
   - **Checks.** Compute `‖z‖∞ < γ1 − β`, `‖LowBits(w − c·s2)‖∞ < γ2 − β`,
     `h = MakeHint(−c·t0, w − c·s2 + c·t0)`, the hint weight `≤ ω`, and
     `‖c·t0‖∞ < γ2`, all on shares.
   - **Opening.** Open the accept bit; if accepted, also open `z` and `h`.

Everything is computed in the arithmetic domain over Z_q, with no edaBits or
daBits:
- **Bit decomposition.** It is exact, following Nishide–Ohta (MP-SPDZ
  `BitDecFull`). Its rejection step is vectorized, which cuts the rounds per
  attempt from about 74,000 to about 3,500.
- **HighBits and LowBits.** They use a bit-level formula that
  `check_decompose_formula.py` proves equal to FIPS 204 `Decompose` for every
  element of Z_q, including the wrap case. The adders in it are carry-lookahead
  adders (a Sklansky parallel-prefix network, logarithmic depth), and the same
  script also runs the program's own adder and `Decompose` code on every element.

The orchestrator never handles `y`, `w`, `w1`, the low bits or any value of a
rejected attempt. The mask is sampled inside the MPC. `ExpandMask` is not
used, so signatures are not byte-identical to a deterministic FIPS 204
signer's, but they have the same distribution.

## Dealerless key generation

With `--dealerless`, no party ever holds `s1` or `s2`:

1. **Seed (phase `coin`).** The MPC opens 256 random bits as the public seed
   `rho`, and the orchestrator computes `A = ExpandA(rho)`.
2. **Key (phase `keygen`).** The MPC samples every coefficient of `s1` and
   `s2` as FIPS 204's `RejBoundedPoly` does for η = 4: a uniform 4-bit value,
   rejected if it is 9 or more, and then `4 − value`. The 5,800 candidates are
   tested at once, and their validity bits, which depend only on fresh
   randomness, are opened. The MPC then computes `t = A·s1 + s2`, opens it,
   and stores `NTT(s1)` and `NTT(s2)` for signing.
3. **Public key.** The orchestrator splits `t` into `(t1, t0)` with
   `Power2Round`, encodes `pk = (rho, t1)` and computes `tr`. `t0` is public, as
   for the handover.

The key has exactly the distribution of FIPS 204 key generation, but there
is no seed `ξ` that reproduces it. Without the signing seed `K`, signing runs
in random mode. A debug run (`--dealerless --debug`, test only) reveals `s1`
and `s2`, and checks that `t = A·s1 + s2` and that every coefficient lies in
[−4, 4].

## Handover and key check

With `--handover`, the key reaches the committee through dealers instead of
directly from the trusted dealer.

1. **Dealing.** The trusted dealer Shamir-shares `(s1, s2)` over Z_q to 5
   dealers with threshold 3 (`--dealers`, `--dealer-threshold`).
2. **Resharing.** A minimal set of 3 dealers reshares: each splits its value
   into n additive sub-shares, one per member. Each member combines what it
   receives with the public Lagrange coefficients and inputs the result.
   (Real dealers would Shamir-share to the members directly; MP-SPDZ's input
   step stands in for that.)
3. **Key check (phase `handover`).** The committee computes, inside the MPC,
   the residual `r = A·s1' + s2' − t` against the public
   `t = t1·2^d + t0`, and opens it. `r` equals `A·Δ1 + Δ2` for the dealers'
   deviation `Δ = (Δ1, Δ2)`, so it depends on the deviation alone. Only if
   `r = 0` does the committee open 6 random linear combinations of the range
   polynomials `x(x²−1)(x²−4)(x²−9)(x²−16)` of all 2,816 coefficients. These
   are zero for an in-range key and uniform otherwise (each has a 1/q chance of
   a false zero). The committee stores the key only if both checks pass.

`t0` is treated as public, as the orchestrator already does for `c·t0`. If
`t0` were dealt as a secret, a dealer could shift `s2` and `t0` together
without changing the linear relation. Whether such a shift passed the range
check would then depend on `s2`, and each rejected handover would reveal a
predicate on `s2`.

The corrupt-dealer scenarios (`--handover offset|shift|consistent`) make one
dealer deviate. The run stops after the check, and succeeds only if the
committee rejects and the opened residual equals the value predicted from the
deviation alone:

- `offset`: a uniform deviation; the residual is nonzero everywhere.
- `shift`: coefficient 0 of `s2` moves by +1. The residual is the same unit
  vector for every key.
- `consistent`: `s1` moves by a unit and `s2` compensates, so the residual is
  zero; the range check rejects.

**Audit mode.** Party 0 supplies the FIPS 204 `ExpandMask` output, and the
orchestrator asserts that every `c~`, every accept bit and the final signature
match the reference byte for byte. This is a test mode only: in it, the
orchestrator knows `y`.

**Debug mode** (`--debug`, test only). The program adds reveals of `w`, `z`
and the check bits. The orchestrator then rebuilds `y = z - c*s1` and replays
each attempt in the FIPS 204 reference, which checks random-mode sampling
exactly. A test enforces that the orchestrator reads these reveals only in
debug mode.

## Running it

It needs an MP-SPDZ build with `atlas-party.x` and the Rust CLI:

```bash
cargo build --features raw-real-mldsa --bin committee_signing_reference
python3 scripts/committee_signing/run_committee_signing.py --mpspdz <MP-SPDZ dir> --parties 15 --mode random --report run.json
```

The orchestrator compiles the three phases for the given n (about 50 s), sets
up TLS certificates, and scrubs the per-party input and persistence files when
it finishes. To build everything and run larger committees on one machine, see
`scripts/desktop/README.md`.

## Results

`artifacts/committee-signing-prototype/summary.md` lists 7 signatures from 3 to
63 parties. Per party, an attempt costs 32 MB at n = 3 and 50 MB at n = 31 and
n = 63, in about 3,500 rounds. Those runs predate the round reduction: with
log-depth adders and merged phase-b bit decompositions, an attempt at n = 3
takes 3,216 rounds and 34.0 MB, against 3,464 rounds and 32.2 MB before
(`round-reduction/` there). With the current defaults (Keccak's theta as one
parity polynomial, preprocessing batches of 100,000), it takes 2,312 rounds
and 45.7 MB semi-honest, and 2,460 rounds and 47.8 MB with the malicious
protocol (`keccak-theta/` there). The `README.md`
there also records the runs that are not in the table. Only the traffic
figures carry over to real deployments; the wall-clock times on one host do
not.

## What this prototype does not establish

- **Full malicious security.** MP-SPDZ's malicious Shamir protocols refuse
  this 23-bit field at 40-bit statistical security. `malicious-atlas-party.x`
  instead checks every product and every opened value with randomness from an
  extension field, and is secure with abort for phases `a` and `b` (see
  `artifacts/committee-signing-prototype/README.md`). It does not check
  input values: phase `key` and audit mode trust them, and in the handover
  the key check rejects wrong dealer values. Signing has been tested up to
  n = 63, and dealerless key generation and the handover at n = 3 and 15,
  all on one host. It has had no outside review.
- **Dealerless keys with a handover.** Dealerless generation signs from the
  committee that generated the key. Handing such a key to another committee
  is not implemented here; the handover starts from a trusted dealer. The handover
  simulates the dealers' arithmetic with one flat Shamir sharing, and dealers
  are not separate processes.
- **Network conditions.** All parties ran on one host, so there is no network
  latency. Each attempt needs about 3,500 rounds, and most of them are the 168
  sequential Keccak layers.
- **Byte-identity with deterministic FIPS 204 signing,** outside audit mode.

## Coordinator binding (2026-10-17)

The coordinator (orchestrator) is no longer trusted for these two points:

- **One phase b per mask.** Phase a stores a public flag `fresh = 1` with y and w. Phase b refuses to
  run unless `fresh = 1`, and sets it to 0 before it uses y. A second phase b on the same mask, with
  another challenge c', would otherwise open z - z' = (c - c') s1 if both attempts were accepted. It
  now aborts ("the stored mask was already used by a phase b"), which is tested. Erasing y alone
  would be unsafe: with y = 0, a later phase b would compute z = c s1, which passes the norm check.
- **Opened values from every member.** Every party prints what the program opens (`-OF .`), and the
  coordinator refuses to use any opened value unless all members report the same output.

**The challenge, t0 and c t0 are bound inside the MPC (S = 1).** Key setup (`key`, `keygen`,
`handover`) also stores shares of t = A s1 + s2, and phase a stores its shares of the c~ bits before it
opens them. Phase b takes c~, c_hat, t0 and c t0 as public input and checks each one, by opening
differences of public values that are zero when the coordinator is honest:

1. stored c~ minus the given c~;
2. NTT(SampleInBall(c~)) minus the given c_hat. Each party computes SampleInBall from the public c~
   on its own, with an exact Keccak-f[1600] on 16-bit regint limbs. MP-SPDZ computes regint
   XOR/AND/OR through the prime field, which is exact only below q, so every bitwise operand stays
   below 2^16;
3. stored t minus the given t0, which must be a multiple of 2^13 with t0 in (-2^12, 2^12], so t0 is
   the true one;
4. c t0 computed from shares minus the given c t0.

Phase b also computes the bit [||c t0|| < gamma2] itself. A dishonest coordinator can therefore only
make phase b abort. Tests at n = 3:
- an audit signature is byte-identical under semi-honest and malicious ATLAS;
- a random-mode signature verifies;
- each of the four tampered inputs is refused, each with its own message.

Cost: about 20 more rounds in phase b. The batched program (S > 1) still takes c and c t0 from the
coordinator; binding them there is the same construction per attempt, not yet done.
