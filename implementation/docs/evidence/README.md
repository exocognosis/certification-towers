# Evidence package for the committee-signing runs (internal, unreviewed)

This page maps the evidence package's contents to what the harness collects, where each item
lives, and what is still missing. The methodology itself is in
[METHODOLOGY.md](METHODOLOGY.md): what is under test, the trust model, the tiers, the 20-cell
matrix, the adversarial catalogue, the pass criteria, and the claim register.

Nothing here has been reviewed outside the team.

## Contents

| Item | What the harness collects | Where | Gap |
|---|---|---|---|
| Methodology | Architecture, trust model, tiers, matrix, pass criteria | [METHODOLOGY.md](METHODOLOGY.md) | none known |
| Pinned build | Repository commit (refused if dirty), MP-SPDZ commit `6a2256e` with the applied patches (and their SHA-256), SHA-256 of every MP-SPDZ machine and Rust binary, `CONFIG.mine`, compiler, rustc, cargo, Python and OpenSSL versions | `build.json` per cell | No container image, so no image digest. Only Rust is pinned (`rust-toolchain.toml`); the rest comes from the host and is recorded. |
| Run harness | One command per cell: `scripts/evidence/run_cell.py --n N --tier T`; `--plan` prints every cell's commands. Fixed seeds in audit mode and in the churn tier. Host CPU, cores, RAM, OS and kernel. | `cell.json`, `host.json`, `limits.json` per cell | Random-mode signing draws its randomness inside the MPC and cannot be seeded: a rerun reproduces pass/fail and costs, not bytes. Network: loopback on one host only. |
| Independent verification | Every signature checked by RustCrypto `ml-dsa` and OpenSSL ML-DSA-65 (3.5 or later), plus a tampered-signature control that both must reject. The Python reference is listed separately and does not count. | `verification.jsonl` per cell | Ubuntu 24.04 ships OpenSSL 3.0 (no ML-DSA): pass `--openssl` with a 3.5 build there, or the cell is FAIL. |
| Adversarial scenario catalogue | 24 scenarios: handover deviations, stale custody share, equivocation, five coordinator tamperings (four with arithmetic SHAKE256, one binary), eight arithmetic and six binary-circuit injections | `adversarial.jsonl`, `adversarial.md`, `adversarial/` per adversarial cell | Attribution: none (secure with abort). Not covered: dealer deadline (M4), transport replay, replacement during handover (M5). |
| Metrics | Rounds, MB per party, wall time per attempt, peak RSS, threads per party, FIPS 204 attempts | `results.jsonl`, `runs/`, `verdict.json` metrics | One host: wall times do not carry over to a network. One random-mode signature per protocol per cell. |
| Raw logs and checksums | Per-run logs and orchestrator reports; SHA-256 of every file in the cell; the cell tarball's SHA-256 | `logs/`, `runs/`, `SHA256SUMS`, `n<N>-<tier>-<commit>.tar.gz` | none known |
| Verdict | PASS, FAIL or INCOMPLETE per cell, re-derivable from the files with `scripts/evidence/verdict.py` | `verdict.json` per cell | none known |
| Claim register | [METHODOLOGY.md, section 9](METHODOLOGY.md#9-claim-register) | | none known |
| Third-party report | Not started | | Not scheduled |

## Earlier results

- The 2026-10-17 desktop baseline (n = 63 … 255, commit `00f73e4`) and binary pass (commit
  `13a991a`) predate the coordinator binding and the binchk machine.
- They are kept as history (branch `results/andrew-desktop-2026-10-17`) but are not cells of
  this matrix. No claim in the register cites them.
