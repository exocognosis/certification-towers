# Architecture

One page. How the committee-signing system behind the Certification Towers measurements is put together, and where each piece lives.

## Data flow for one checkpoint

```
validator node(s)                       committee member hosts                              chain / verifier
-----------------                       ----------------------                              ----------------
block h finalized  --(own RPC)-->  member.py (one per validator host)
                                     - recomputes seat map from stake (pos::seats floor rule)
                                     - checks finality proof / votes (latagg-checkpoint member-check[-v2])
                                     - builds checkpoint message mu (latagg-checkpoint message)
                                     - keeps its own attempt budget (kappa_max, a_max)
                                            |
coordinator (run_committee_signing.py --members): schedules only, relays certificates
                                            |
                                     MP-SPDZ parties (one per seat), ATLAS / malicious ATLAS
                                     programs: mpc/Programs/Source/mldsa65_sign_attempt.mpc
                                       phase coin/keygen  dealerless key, opens t only
                                       phase a            y, w1 = HighBits(Ay), opens c~
                                       phase b            z, checks, hints, opens accept bit (and z, h)
                                            |
                                     signature (c~, z, h)  --> latagg-checkpoint assemble  -->  certificate
                                                                                              latagg-checkpoint verify
                                                                                              any FIPS 204 verifier
```

## Components

| Path | Language | Role |
|---|---|---|
| `src/pos/` | Rust | Certificate and rotation message formats (v1, v2 with vote root), seat apportionment, re-anchor. Spec: `docs/core/CERTIFICATE-V2.md` |
| `src/checkpoint.rs`, `src/bin/latagg_checkpoint.rs` | Rust | `latagg-checkpoint` CLI: build, assemble and verify certificates and rotations, member checks |
| `src/bin/committee_signing_reference.rs` | Rust | Reference key generation and signing used to cross-check MPC output |
| `src/` (other modules) | Rust | Earlier threshold and aggregation research API (type-state boundary, backends). See `docs/README-earlier-aggregator.md` |
| `scripts/committee_signing/` | Python | Member daemon (`member.py`), coordinator (`run_committee_signing.py`), sessions, handover and custody, re-key producer (`rekey_block.py`), tower certifier daemon (`tower_certifier.py`), ML-DSA-65 Python reference (`mldsa65_ref.py`) |
| `mpc/Programs/Source/` | MP-SPDZ | The signing circuit (`mldsa65_sign_attempt.mpc`) and ExpandMask |
| `mpc/mp-spdz-malicious-atlas/` | C++ | ATLAS with abort against a malicious minority, built against MP-SPDZ. Derived from MP-SPDZ, see its NOTICE |
| `mpc/mp-spdz-patches/` | patch | Patches applied to MP-SPDZ at the pinned commit (post-quantum TLS, 256-bit PRNG seeds, field fixes) |
| `integrations/cometbft/` | Go, Python | CometBFT localnet and commit (quorum certificate) extraction |
| `integrations/dytallix/` | Go, Python | Vote check against a Dytallix devnet and the devnet harness used for the live runs. The chain itself is not in this repository |
| `scripts/desktop/` | Python, shell | One-host scaling sweep (desktop-2026-10-20 dataset) |
| `scripts/gate/` | Python | Multi-host gate harness on temporary cloud servers (gate24, gate63, step6, gate4, gate48). Taken from branch `gate/batches` |
| `formal/lean/` | Lean | Small Lean development for this code base. The paper's Lean libraries are in `../lean/` and `../lean-games/` |
| `demo/` | shell, Rust | One-command demos |
| `tests/`, `script_tests/` | Rust, Python | Test suites |
| `artifacts/` | data | Committed evidence that tests read. MP-SPDZ `Player-Data` (local TLS keys and MAC shares) removed |

## Trust boundaries

- The coordinator is untrusted for what is signed: members derive mu themselves and the MPC compares all members' mu before signing.
- Members trust their own validator node for chain state.
- The MPC is honest-majority with security with abort. It does not give identifiable abort.
- On one host (desktop runs, rehearsals) all members run on one machine, so the operator sees every member. Only the multi-host runs separate members across hosts.
