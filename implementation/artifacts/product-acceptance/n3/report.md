# Acceptance report

- Commit: `035f090c9c02ef449edb4b4d42bf187f2f15bdaf` (tree `e3b4637793e7b385711b973be24bbb7a3c13dc52`)
- Note: The run tested git tree e3b4637793e7b385711b973be24bbb7a3c13dc52: commit 6fb9a34 plus the 7-line injection-classification change, uncommitted at run time. After #139 was squash-merged into main (tree-identical to the base), these commits were rebased onto main; commit 035f090c9c02ef449edb4b4d42bf187f2f15bdaf has exactly tree e3b4637793e7b385711b973be24bbb7a3c13dc52.
- Host: Darwin arm64, 8 CPUs; rustc 1.96.0 (ac68faa20 2026-05-25); Python 3.12.8
- Date: 2026-10-14T15:14:17+00:00
- Tier: 1 (MPC committees of n = 3, MP-SPDZ `6a2256e327`)

| Check | Status | Features | Detail | Time |
|---|---|---|---|---|
| `T0.build` | **PASS** | LA-03 | binaries built | 0.2 s |
| `T0.rust` | **PASS** | LA-01, LA-02, LA-04, LA-10, LA-11 | 592 passed, 0 failed, 0 ignored, 50 test binaries | 106.9 s |
| `T0.lint` | **PASS** |  | fmt clean, clippy clean | 0.4 s |
| `T0.scripts` | **PASS** | LA-05, LA-06, LA-07, LA-08 | 287 run, 0 failed, 0 skipped | 130.2 s |
| `T0.artifacts` | **PASS** | LA-05, LA-06, LA-07, LA-08, LA-12 | 39/39 signatures re-verified from bytes | 0.4 s |
| `T0.cli` | **PASS** | LA-01, LA-02, LA-03 | 3-epoch rotation chain and certificate accepted; tampered, wrong-key, wrong-genesis, skipped-epoch, malformed and unsigned inputs rejected | 0.4 s |
| `T0.demo` | **PASS** | LA-12 | independent verifier accepts the committed signature | 0.3 s |
| `T1.audit` | **PASS** | LA-05, LA-09 | n=3 semi-honest, 1 attempts, byte-identical=True, certificate verified=True | 43.1 s |
| `T1.dealerless` | **PASS** | LA-06, LA-07, LA-09 | n=3 malicious-with-abort, dealerless key, 7 attempts, certificate verified=True | 135.8 s |
| `T1.rotation` | **PASS** | LA-02, LA-07, LA-09 | light client: genesis committee key -> rotation -> epoch-1 committee certificate, valid=True (two independent dealerless committees) | 202.6 s |
| `T1.handover` | **PASS** | LA-08 | honest handover accepted and signed=True, corrupt (offset) handover rejected=True | 111.6 s |
| `T1.injection` | **PASS** | LA-06 | 6 deviation scenarios abort before protected openings | 131.5 s |

**Result: PASS** (12/12 checks passed).
