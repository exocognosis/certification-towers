# Claims map: paper and data to code

Every measured claim in the papers, the code that produced it, and how far it can be rerun from this repository. Paths are relative to `implementation/`. Datasets are in `../data/`.

**Snapshot.** This directory is a history-free snapshot of branch `core/v1` at `e573a79` (2026-12-10) of the private development repository, plus `scripts/gate/` as of commit `205208a` (2026-11-18), the harness gate4 recorded in `fleet.json` (`gate_commit`). It differs from branch `gate/batches` at `a1c5904` only in `devnet_fleet.py`, which at `205208a` starts the devnet with `--archive` as gate4 did. **The measured runs used earlier commits.** Each row names the commit the run recorded. Code that changed between that commit and this snapshot is called out under *Known gaps*.

## Datasets and measured claims

| Claim / dataset | Code path and entry point | Commit the run used | How to rerun | Expected output | Needs beyond this repo |
|---|---|---|---|---|---|
| One-host scaling, n = 63 to 255, semi-honest and malicious-with-abort, audit and random (`data/desktop-2026-10-20/`, desktop_night.py) | `scripts/desktop/install.sh`, `scripts/desktop/sweep.py`, which drives `scripts/committee_signing/run_committee_signing.py` | `9807a26` on branch `bench/desktop-2026-10-20`, based on `6eb3a26` | `scripts/desktop/install.sh`, then `sweep.py --mpspdz DIR --parties 63,95,127,191,255` | `results.jsonl`, `round_cost.jsonl` and per-run JSON with the round counts and MB in `../results/desktop_night.txt` | A 64-thread Linux host, many hours. Not rerun for this release |
| Audit runs byte-identical to two reference signers (34 runs) | `run_committee_signing.py --mode audit` compares with `mldsa65_ref.py` and `committee_signing_reference` (`signature_matches_reference`) | as above | as above, `--mode audit` | `signature_matches_reference: true` per run | as above. **Unverified** for this release: the count of 34 is taken from the paper |
| Rehearsals: n = 15, 0 and 50 ms injected delay, S = 1 and 4 (`data/gate-rehearsal/`) | `scripts/gate/rehearsal.py` | **Unknown.** `summary.json` records only `version: 2`. Likely branch `mvp/gate-rehearsal` (Nov 8 to 9), unverified | `rehearsal.py --out DIR --mpspdz MP-SPDZ_DIR --powers 5,4,3,3 --seats 15` | `summary.json` with acceptance and p50/p95, reduced by `../scripts/rehearsal_numbers.py` | One host with MP-SPDZ, Linux netem for delay |
| gate24: 15 seats, 2 hosts, 24/24 (`data/gate-fleet/gate24/`) | `scripts/gate/fleet.py` (`up`, `provision`, `configure`, `run`) | `10a7556` (branch `gate/16v`) | `fleet.py up/provision/configure/run` with the configuration in `fleet.json` | `report.json`, `summary.json` | Two cloud hosts (Hetzner `hcloud` CLI, `GATE_HCLOUD_CONTEXT`, `GATE_HCLOUD_SSH_KEY`) |
| gate63: 63 seats, 16 members, 2 hosts, 24/24 (`data/gate-fleet/gate63/`) | `scripts/gate/fleet.py` | `d44a4f4` (branch `gate/*`) | as gate24 | as gate24 | as gate24 |
| step6: acceptance run (`data/gate-fleet/step6/`) | `scripts/gate/fleet.py`, `scripts/committee_signing/fleet_acceptance.py` | `b6b0a63` (in `core/v1`). Harness: `058456a` (recorded; differs from the published `scripts/gate/` in 4 files) | as gate24, then `fleet_acceptance.py OUT` | `acceptance.json` | as gate24 |
| gate48: live chain, 60 seats, 15/15 | `scripts/gate/devnet_fleet.py`, `integrations/dytallix/harness/` | `8bc8970` (in `core/v1`). Harness commit unknown | `devnet_fleet.py validators-provision / devnet-start / configure / run` | `devnet-status.jsonl` | Three cloud hosts and the Dytallix chain (below). **Summaries not published**: only in host archives |
| gate4: live four-validator chain, 60 seats, 21/21 epochs, p50 1,591 s, p95 4,263 s, max 5,074 s (`data/gate-fleet/gate4/`) | `scripts/gate/devnet_fleet.py`, `integrations/dytallix/harness/certifier.py`, `scripts/committee_signing/tower_certifier.py`, `member.py` | Members: `ed61b71` (in `core/v1`). Harness: `205208a` (recorded as `gate_commit`; the published `scripts/gate/` is this commit, with the cloud context and SSH key id templated). Chain: Dytallix `6886eb8` (below) | **The verdict reruns from published data:** `python3 -I scripts/gate/gate_verdict.py ../data/gate-fleet/gate4/devnet-status.jsonl --epoch 8200 --need 24 --json` | Identical to `../data/gate-fleet/gate4/verdict-need24.json` (checked for this release) | The run itself needs three cloud hosts and the chain |
| Certificate size: 3,475 bytes with a 16-byte chain id | `src/checkpoint.rs`, `src/pos/message.rs`, `latagg-checkpoint assemble` | `core/v1` | `latagg-checkpoint message`, sign with `committee_signing_reference sign`, then `latagg-checkpoint assemble`, with a 16-byte `--chain-id` | **Checked for this release:** 3,475 bytes for version 2 (with `--vote-root`), 3,443 bytes for version 1. The live runs produced version 1 certificates | none |
| Tampering at n = 3: 19/19 and 18/18 scenarios abort | `scripts/committee_signing/malicious_injection.py` | **Unverified**: the paper does not name a commit | `malicious_injection.py` (see its docstring) | every scenario aborts | MP-SPDZ |
| Dealerless key setup, FIPS 204 KeyGen distribution conditioned on no abort | `mpc/Programs/Source/mldsa65_sign_attempt.mpc`, phases `coin` and `keygen`; `run_committee_signing.py --dealerless` | `core/v1` | `demo/run_committee_demo.sh` | public key accepted by the RustCrypto verifier | MP-SPDZ |
| One standard ML-DSA-65 signature from a committee, verified by an unmodified verifier | all of the above | `core/v1` | `demo/run_committee_demo.sh` | `PASS` | MP-SPDZ |
| Local multi-epoch runs, one machine, 12 seats, S = 1: not comparable to gate4 (`data/local-2026-12-11/`) | `integrations/dytallix/harness/local_run.py`, `local_summary.py` | `a03a4ee`; baseline member files byte-identical to `e573a79` | `local_run.py` (see the data README) | per-boundary latency and signed heights as in the data README | Docker, public `DytallixHQ/dytallix@6886eb8` |

**The chain behind the live runs.** gate4 and gate48 ran on a Dytallix devnet built from Dytallix commit `6886eb8` (branch `towers/public-hooks`, 2026-11-13). That commit is public: [`DytallixHQ/dytallix` branch `towers/public-hooks`](https://github.com/DytallixHQ/dytallix/tree/towers/public-hooks), published 2026-12-10. `integrations/dytallix/votecheck` builds against that fork's CometBFT (`node/consensus/cometbft/upstream`, with the `mldsa65` key type). Point `DYTALLIX_REPO` at a checkout of that commit; the three Go cross-check tests in `tests/dytallix_opening.rs` pass against it, and CI runs them.

## Known gaps, checked against this code

| Gap | What the code at `core/v1` does | What the measured runs did |
|---|---|---|
| **Certificate vote root (v2)** | Implemented. `src/checkpoint.rs` has `vote_root: Option<[u8; 32]>` (version 2). `member.py` builds and checks the root, but only for `finality: mldsa-votes`. `latagg-checkpoint verify-chain` and `verify-log` accept only version 1 unless `--certificate-version 2` is passed | Version 1 certificates. `member.py` at `ed61b71` and `8bc8970` has no vote-root code. No measured run committed votes under R |
| **κ_max enforcement** | Members enforce it: `member.py` reads `kappa_max` and `a_max` (lifetime cap, default 2^40) and refuses configurations below one window. Added on 2026-12-08 to 2026-12-10 | Enforced by the coordinator only. Members had no cap at `ed61b71`. The coordinator default depends on the path: `run_committee_signing.py --max-attempts` defaults to 40 (one-shot and fleet runs), but the live-chain path (`tower_certifier.py` `max_attempts`, `members_dev.py`, `scripts/gate/devnet_fleet.py`) defaults to 64. The value gate4 and gate48 actually used is not recorded in `data/`: unverified |
| **Re-key producer** | Code exists: `scripts/committee_signing/rekey_block.py` assembles re-key payloads, and members sign `authorise-rekey` (commit `060bb29`, 2026-12-10). It does not decide that a key is lost or submit the block | Not present. Never run on a chain |
| **Finality at signing time** | `finality: cometbft` checks Ed25519 precommits (classical) through `integrations/cometbft`. `finality: dytallix` checks ML-DSA-65 validator votes. `mldsa-votes` is the v2 path | gate4 and gate48 used `dytallix` finality (ML-DSA-65 votes). CometBFT runs check classical Ed25519 commits, so on stock CometBFT the input to the committee is classically signed |
| **Operator trust in simulated members** | `member.py` is one daemon per validator host and makes its own TLS keys | Desktop runs and rehearsals put every member on one host: one operator sees everything. Fleet runs used two hosts with several seats per host (for example gate24: 11 and 4 parties) |
| **Identifiable abort** | Not implemented. The MPC is security with abort | same |
| **Live chain dependency** | The Dytallix devnet and its CometBFT fork are outside this repository | as above |

## Code versus paper

Listed here, not aligned in either direction.

| Paper text | Code | Status |
|---|---|---|
| Short paper, open problems: the re-key producer and members signing re-key authorisations have "no code yet" | `rekey_block.py` and `member.py authorise-rekey` exist at `core/v1` (commit `060bb29`, 2026-12-10). Never run on a chain | Paper predates the code |
| Short paper: member-side enforcement of κ_max and the R_key ledger is *built*; the paper's measured-runs paragraph says κ_max "was enforced by the coordinator (default 40), not by members" | Members enforce `kappa_max` (default 512) and `a_max` (default 2^40) at `core/v1`. At the run commits the live-chain coordinator default was 64, not 40 (see the κ_max row above) | "default 40" holds for `run_committee_signing.py`; for gate4 and gate48 the cap used is unverified |
| Both papers: certificate 3,475 bytes with a 16-byte chain identifier (with vote root R); full paper: measured runs used a 17-byte identifier and produced 3,476 bytes | Reproduced: version 2 is 3,475 bytes and version 1 is 3,443 bytes (3,459 + chain and 3,427 + chain). gate4 and gate48 produced version 1 certificates (no R) | Size formula agrees. Which run produced the 3,476-byte figure is not identified in `data/`: unverified |
| Full and short papers: the gate48 run (15/15 epochs) | Its per-certificate results are only in raw host archives, not in `data/` | Reported from the paper, not rerunnable from this repository |
| Rehearsal runs | Commit not recorded in `summary.json` | Unknown |
| Scheduling window: on-time members were thought to block for up to the 3,600 s phase timeout when one member is late, losing several 875 s windows (a hypothesis for the gate4 tail, not a paper claim) | Local runs: no on-time member's phase longer than 70.7 s; MP-SPDZ fails within about 60 to 70 s with a party absent; a late member costs one window | Hypothesis refuted locally; gate4 p95 4,263 s unexplained |
| Measured runs used classical TLS between members | `mpc/mp-spdz-patches/pq-tls.patch` (TLS 1.3, X25519MLKEM768, ML-DSA-65 certificates) is applied to every build since `e573a79`; the local runs used it | New since the measured runs; not measured on WAN |
| κ_max default | Members default to 512; at the live path's 64 attempts per epoch it is never reached. Shown binding with `kappa_max` 4 in `data/local-2026-12-11/` | Enforced; not binding at defaults |

## AUDIT.md code items, rechecked against this code

The repository's `AUDIT.md` section 4 was written against earlier code. Rechecked here, not copied:

| Item | Status in `core/v1` |
|---|---|
| K1, no vote root in the certificate | No longer true: version 2 with the vote root is implemented (see the gaps table). AUDIT.md's "not implemented" is stale for this code. It remains true for the code the live runs used |
| K2, truncating `as u16` length casts | Still true: `src/transcript.rs` lines 112 and 119 |
| K3, ValidatorId 65535 | Fixed, as AUDIT.md says |
| K5, classical finality at signing time | Still true for `finality: cometbft` (see the gaps table) |
| K6, coordinator writes each member's μ | `member.py` derives μ itself when it checks a request (line 840), and the sign step charges κ_max per μ. Whether the sign step refuses a μ other than the one it checked was not traced for this release: unverified |

## Checked for this release

See the implementation README for the exact commands and results: test counts, the demo transcript, the certificate size and the gate4 verdict recomputation.
