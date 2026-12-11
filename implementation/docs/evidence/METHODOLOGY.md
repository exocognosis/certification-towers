# Evidence methodology: committee signing for threshold ML-DSA-65

**Status: internal, unreviewed.** No one outside the team has reviewed this document or the runs
it describes.

This document fixes, before any result is published, what is tested, under which trust model,
how each cell of the test matrix runs, and when a cell passes. A reviewer should be able to rerun
any cell with one command and get the same verdict from the same files.

## 1. What is under test

**Committee signing.** A committee of n = 2t + 1 parties holds Shamir shares of an ML-DSA-65
key and runs FIPS 204 signing inside an MP-SPDZ honest-majority MPC (ATLAS). The output is one
standard ML-DSA-65 signature that an unmodified FIPS 204 verifier accepts.

- **Protocols:**
  - semi-honest ATLAS (`atlas-party.x`);
  - malicious-with-abort ATLAS (`malicious-atlas-party.x`);
  - for binary SHAKE256, `malicious-atlas-party-binchk.x`, whose binary circuit is checked over
    GF(2^128) with recorded bitness claims and a 2^-λ daBit consistency check (λ = 128).
- **SHAKE256 in phase a:**
  - arithmetic (θ = parity);
  - binary shares (θ = binary; docs/cryptography/binary-keccak.md, binary-overlay-status.md).
- **What the MPC opens:** c~ and the accept bit of every attempt, and (z, h) of the accepted
  attempt only. Program audit: `script_tests/test_committee_signing_prototype.py`.
- **Coordinator binding:** the coordinator relays public values between phases. Phase b
  checks inside the MPC that:
  - c~ is the value phase a computed;
  - c_hat = NTT(SampleInBall(c~));
  - t0 matches the stored t;
  - c·t0 is the product of the bound c and t0.
  It also allows one phase b per mask. This holds for S = 1 and per attempt for S > 1, and
  for both SHAKE256 modes: under θ = binary, phase a converts c~ from binary to arithmetic
  shares with daBits and stores them (`binary_to_arith`), so the first check applies as under
  θ = parity. The daBit consistency check of binchk covers the conversion.

**Custody tree and handover.**
- Validators hold a hierarchical majority Shamir sharing of (s1, s2) (paper: shape (45,45,5),
  10,125 validators).
- A minimal authorized set reshares to the committee.
- Inside the MPC the committee checks A·s1' + s2' = t and the coefficient ranges before it
  stores the key.
- Replacing a validator re-deals only its bottom gadget's sharing.

**Not under test:** consensus integration, per-block signing, or any network other than loopback
on one host.

## 2. Trust model

| Component | Model in these runs |
|---|---|
| Committee members | Up to t of n = 2t + 1 deviate arbitrarily (malicious protocol) or follow the protocol (semi-honest protocol). Honest majority. |
| Abort | Secure with abort, **not identifiable abort**. An abort shows that a party deviated, not which one. |
| Coordinator | Untrusted for c~, the challenge, t0 and c·t0 (bound inside the MPC, section 1); trusted to deliver messages (it can always stall the run). |
| Key setup | Trusted dealer (correctness, scale and adversarial tiers), or the custody tree (churn tier). |
| Custody dealers | May deviate in the handover; the in-MPC key check must reject. They are simulated in one process and reshare in the clear to the members' input files. No dealer verification or failed-dealer recovery yet (roadmap M4). |
| Network | Loopback TCP on one host; no network adversary; wall times do not carry over to a network. |
| Randomness | Audit mode uses fixed seeds and is byte-reproducible. Random mode draws its randomness inside the MPC, which cannot be seeded, so a rerun reproduces pass/fail and costs, not bytes. |

## 3. Tiers

| Tier | What runs | What it shows |
|---|---|---|
| **Correctness** | One audit-mode signature for each protocol and SHAKE256 mode: seed `11…11`, rnd `03…03`, message `checkpoint 1` (FIPS 204 accepts attempt 0) | The committee computes exactly FIPS 204: the signature is byte-identical to the Python reference and to the RustCrypto signer |
| **Scale** | One random-mode signature per protocol and SHAKE256 mode | Cost per attempt (rounds, MB per party, wall time, peak RSS, threads) and the number of FIPS 204 attempts, under the protocol's own randomness |
| **Adversarial** | The attack catalogue (section 5) at this n | Every deviation ends in its expected outcome |
| **Churn** | Custody tree (9,5,3), then 3 epochs of 2 replacements each. Per epoch: a departed validator deals its old share (must be rejected), an honest handover, and the committee signs. Fixed key and churn seeds per n. Plus the structural churn demo on the 10,125-validator tree. | Churn costs at most k_L share changes per replacement; stale shares stop working; the committee keeps signing with the handed-over key |

Protocols per cell:
- semi-honest and malicious-with-abort with θ = parity;
- semi-honest (n ≤ 127 only, because the GF(2^8) extraction matrix needs 2n ≤ 256 points) and
  binchk with θ = binary.

The adversarial and churn tiers use the malicious protocol.

## 4. Matrix

Sizes n = **63, 95, 127, 191, 255** (t = 31, 47, 63, 95, 127), times the four tiers: 20 cells.
Sizes 3 and 7 are smoke runs outside the matrix.

These are the sizes of the 2026-10-17 baseline (Andrew's desktop, commit `00f73e4`). That
baseline predates the coordinator binding (`47afcc9`, `69fcf56`, `0739dbf`), the binchk machine
and λ = 128. It is therefore not evidence for this matrix, and every cell is rerun at the pinned
commit. n must be odd (n = 2t + 1), so 256 is not a valid size.

## 5. Adversarial catalogue

Each row records what was attempted, the expected outcome, the observed outcome, and the
evidence files. Attribution is "none" for every row.

| Scenario | Attempted | Expected |
|---|---|---|
| handover-offset | A dealer deals value + e (uniform) | Rejected by the in-MPC key check |
| handover-shift | A dealer shifts s2 by a unit | Rejected by the key check against the public t |
| handover-consistent | A shift that satisfies A·s1 + s2 = t | Rejected by the range check |
| custody-stale-share | A replaced validator deals its pre-churn share | Rejected; no key stored |
| equivocation | One member derived a different message | Abort before c~ is opened |
| coordinator-ctilde | Phase b is given another c~ (c_hat and c·t0 consistent with it) | Abort before the accept bit is opened |
| coordinator-challenge | Phase b is given c_hat of another c | Abort before the accept bit |
| coordinator-t0 | Phase b is given a wrong t0 | Abort before the accept bit |
| coordinator-ct0 | Phase b is given a wrong c·t0 | Abort before the accept bit |
| coordinator-binary-ctilde | As coordinator-ctilde, with binary SHAKE256 (binchk) | Abort before the accept bit |
| inject-square, -validity, -opening | One party corrupts a product or opening before the mask validity bits | Abort before V0 |
| inject-adder, -keccak | One party corrupts a HighBits adder or a SHAKE256 product | Abort before c~ (V1) |
| inject-phase-b | One party corrupts a phase b product | Abort before the accept bit (V2) |
| inject-keygen | One party corrupts dealerless key generation | Abort before t is opened |
| inject-handover | One party corrupts the handover's range check | Abort before the range sums are opened |
| inject-bin-and, -bin-open, -bin-ctilde | One party corrupts a binary AND or a binary opening (binchk) | Abort before c~ |
| inject-dabit-flip, -dabit-x | One party gives a daBit inconsistent halves, or a non-bit binary half | Abort before c~ (daBit check / bitness claims) |
| inject-dabit-flip-ctilde | As dabit-flip, for a daBit that converts c~ back to arithmetic shares (it would store another c~) | Abort before c~ (daBit check) |

Coverage of the minimum catalogue in the commercialization plan:

| Plan item | Covered by |
|---|---|
| Corrupt dealer deals a wrong share | handover-offset, -shift, -consistent; custody-stale-share |
| Dealer misses its deadline | **Not covered** (failed-dealer recovery, roadmap M4) |
| Malformed or replayed messages | Partly: equivocation, injections, coordinator tampering. **No transport-level replay test.** |
| A party aborts mid-attempt | Injection rows (abort, no attribution) |
| Coalition below threshold learns the key | Proof claim (committee security note, internal, unreviewed), not a run. The program audit checks what is opened. |
| Validator replacement during handover | **Not covered** (overlapping committees, roadmap M5) |

## 6. Pass criteria

`scripts/evidence/verdict.py` applies these from the cell's files alone. A cell is **PASS** when
every check holds, **FAIL** when one fails, and **INCOMPLETE** when a required file or run is
missing or was skipped (for example, for memory).

Every cell:
- the build is the pinned commit, the tree is clean, and every MP-SPDZ patch is applied
  (`build.json`);
- every machine the cell ran is hashed in `build.json`;
- every file matches `SHA256SUMS`, and no file is unlisted.

By tier:
- **Correctness:** every planned run succeeded, its signature is byte-identical to both
  references, and it verifies.
- **Scale:** every planned run produced a verified signature.
- **Correctness, scale and churn:** every signature is accepted by both independent verifiers:
  RustCrypto `ml-dsa` and OpenSSL ML-DSA-65 (3.5 or later). A one-bit-tampered copy is rejected
  by both. The repository's Python reference is recorded but does not count as independent.
- **Adversarial:** every catalogue scenario is present and ended as expected.
- **Churn:**
  - every epoch handed over, signed and verified;
  - every stale-share handover was rejected with no key stored;
  - shares changed per replacement ≤ the leaf arity;
  - the structural demo passed.

A failed cell is kept and published with its cause, not dropped or rerun until it passes.

## 7. Running a cell

Build MP-SPDZ and the binaries with `scripts/desktop/install.sh --binary` (MP-SPDZ `6a2256e`,
patches in `mpc/mp-spdz-patches`), then:

```
python3 scripts/evidence/run_cell.py --mpspdz MPSPDZ --out OUT --n 63 --tier correctness \
    --openssl /path/to/openssl-3.5
python3 scripts/evidence/run_cell.py --plan            # every cell's commands
python3 scripts/evidence/verdict.py OUT/n63-correctness   # re-decide from the files
```

Each cell writes `OUT/n<N>-<tier>/` and `OUT/n<N>-<tier>-<commit>.tar.gz`. The directory holds:
- `cell.json`: commands, exit codes, host and seeds;
- the runs' outputs and logs;
- `build.json`, `verification.jsonl` and `SHA256SUMS`;
- `verdict.json`: the checks and the metrics.

A cell directory is tied to one commit; rerunning at another commit needs a fresh directory.

## 8. Known gaps and limits

- **Network:** loopback on one host only. Multi-host runs with real latency are the next step.
- **Pinned toolchain:** Rust is pinned (`rust-toolchain.toml`) and MP-SPDZ by commit. The C++
  compiler, Python and OpenSSL come from the host and are recorded, not pinned. No container
  image yet.
- **Binary mode on the GF(2^128) machine:** `malicious-atlas-party-gf128.x` has no daBit
  consistency check, so its c~ conversion (section 1) is not covered. binchk is the malicious
  binary machine of record; gf128 is kept for comparison only.
- **Custody dealers:** simulated in one process; no dealer verification or failed-dealer
  recovery (M4). No overlapping committees (M5).
- **Random-mode statistics:** one random-mode signature per protocol per cell gives an attempt
  count, not a distribution. Abort-rate and attempt distributions need repeated runs.
- **Security bounds:**
  - Per-attempt soundness of the malicious checks is about 2^-127.6 with arithmetic SHAKE256,
    and about 2^-118.7 with binchk at λ = 128 (docs/cryptography/malicious-committee-security.md).
  - These are internal proofs, unreviewed; Lemma 8 and ε_prod are machine-checked in Lean.

## 9. Claim register

Status labels follow the paper: proved (internal proof, unreviewed), derived, measured, heuristic,
conjecture. "Measured" claims cite only cells run at the pinned commit.

| Claim | Status | Evidence |
|---|---|---|
| Committee signatures are standard FIPS 204 ML-DSA-65 signatures | measured | correctness cells: `results.jsonl`, `verification.jsonl` |
| The committee computes exactly FIPS 204 (byte-identical in audit mode) | measured | correctness cells |
| The committee opens only c~, the accept bit, and (z, h) of the accepted attempt | proved; program audit | committee security notes; `test_committee_signing_prototype.py` |
| A dishonest coordinator cannot substitute c~, the challenge, t0 or c·t0 (θ = parity and θ = binary with binchk) | measured; proof in the committee-route note | adversarial cells, coordinator rows |
| An error injected by one party aborts the malicious protocol before the protected opening | measured; secure with abort proved | adversarial cells, inject rows |
| A deviating handover dealer is rejected inside the MPC | measured | adversarial cells, handover rows |
| Replacing a validator changes at most k_L shares; 5 of 10,125 in the (45,45,5) tree | proved (Prop. churn, Lean), measured | churn cells: `churn.json` |
| A departed validator's old share no longer works | proved, measured | churn cells; custody-stale-share rows |
| The committee signs with the key handed over from the custody tree after churn | measured (simulated dealers, one host) | churn cells: `extra/custody-churn.json` |
| Cost per attempt at n = 63 … 255 on one host | measured | scale and correctness cells: `verdict.json` metrics |
| Validated to N signers | only for N where all four tiers PASS at the pinned commit | `verdict.json` per cell |
| Signing while a replacement is in progress | not shown (M5) | none |
| Costs over a real network | not measured | none |
| Identifiable abort | not claimed | none |

## 10. Runs so far

| Cells | Commit | Host | Verdicts |
|---|---|---|---|
| n = 3, all four tiers (smoke, outside the matrix) | `fefa279` | MacBook Air M3 | correctness, scale, adversarial (22 of 22 as expected), churn: all PASS |
| n = 3, binary c~ binding (direct runs, see the commit) | `2b0a25a` | MacBook Air M3 | binary audit byte-identical (semi-honest, binchk; S = 1 and 2); four coordinator tamperings under binchk refused; six binary injections abort before c~. Control at `fefa279`: the substituted c~ was accepted and (z, h) opened. Cost: binchk +14 rounds and +1.3 MB per party per attempt; semi-honest +4 rounds. |

The full matrix has not been run at this commit. It is scheduled for when an outside reviewer is
engaged, on cloud compute. The large cells take days on one host
(n = 255 malicious: about 1.5 h per attempt on a 64-thread desktop).
