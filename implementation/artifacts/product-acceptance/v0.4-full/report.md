# Acceptance report

- Commit: `324df1f4d5b44a4b2e6c9a16d17a829893b50d45`
- Host: Darwin arm64, 8 CPUs; rustc 1.96.0 (ac68faa20 2026-05-25); Python 3.12.8
- Date: 2026-10-14T17:29:07+00:00
- Tier: 1 (MPC committees of n = 3, MP-SPDZ `6a2256e327`)

| Check | Status | Features | Detail | Time |
|---|---|---|---|---|
| `T0.build` | **PASS** | LA-03 | binaries built | 0.2 s |
| `T0.rust` | **PASS** | LA-01, LA-02, LA-04, LA-10, LA-11 | 596 passed, 0 failed, 0 ignored, 50 test binaries | 136.3 s |
| `T0.lint` | **PASS** |  | fmt clean, clippy clean | 0.9 s |
| `T0.scripts` | **PASS** | LA-05, LA-06, LA-07, LA-08 | 287 run, 0 failed, 0 skipped | 169.0 s |
| `T0.artifacts` | **PASS** | LA-05, LA-06, LA-07, LA-08, LA-12 | 39/39 signatures re-verified from bytes | 0.4 s |
| `T0.cli` | **PASS** | LA-01, LA-02, LA-03 | 3-epoch rotation chain and certificate accepted; tampered, wrong-key, wrong-genesis, skipped-epoch, malformed and unsigned inputs rejected | 0.4 s |
| `T0.demo` | **PASS** | LA-12 | independent verifier accepts the committed signature | 0.3 s |
| `T1.audit` | **PASS** | LA-05, LA-09 | n=3 semi-honest, 6 attempts, byte-identical=True, certificate verified=True | 53.2 s |
| `T1.dealerless` | **PASS** | LA-06, LA-07, LA-09 | n=3 malicious-with-abort, dealerless key, 3 attempts, certificate verified=True | 110.7 s |
| `T1.rotation` | **PASS** | LA-02, LA-07, LA-09 | light client: genesis committee key -> rotation -> epoch-1 committee certificate, valid=True (two independent dealerless committees) | 350.8 s |
| `T1.handover` | **PASS** | LA-08 | honest handover accepted and signed=True, corrupt (offset) handover rejected=True | 140.1 s |
| `T1.injection` | **PASS** | LA-06 | 6 deviation scenarios abort before protected openings | 151.6 s |
| `T1.continuous` | **PASS** | LA-02, LA-07, LA-09, LA-14, LA-15 | epoch 0: 2 certificates + rotation; epoch 1: 2 certificates; every request carried 3-of-4 validator votes checked by each member; stale height refused=True; 2-of-4 votes refused=True; log verified=True (4 certificates, 1 rotation); out-of-order log rejected=True | 358.1 s |
| `T1.equivocation` | **PASS** | LA-15 | member 1 derived a different message: MPC aborted=True, any attempt completed=False | 51.0 s |
| `T2.cometbft` | **PASS** | LA-14, LA-15, LA-16 | CometBFT 0.38.26 localnet, 4 validators, chain chain-CsMXxj: 4 finalized blocks certified across 2 epochs; members checked each commit through their own validator nodes; forged block hash refused=True; rotation without its transaction refused=True; log verified=True; certified hashes match the chain=True | 615.8 s |

**Result: PASS** (15/15 checks passed).
