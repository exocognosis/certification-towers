# Certification Towers: implementation

The system measured in the Certification Towers papers: a committee of validators signs one standard ML-DSA-65 (FIPS 204) signature per checkpoint inside an honest-majority MPC, and any unmodified FIPS 204 verifier accepts it.

**Research code. No external cryptographic review. Not for production use.** See [SECURITY.md](SECURITY.md).

- [ARCHITECTURE.md](ARCHITECTURE.md): one page on components, data flow and trust boundaries.
- [CLAIMS.md](CLAIMS.md): **start here if you are checking the papers.** Each measured claim and dataset mapped to code path, entry point, commit, rerun command and what cannot be rerun without cloud hosts. It also lists the known gaps, checked against this code.

## What this snapshot is

This directory is a history-free snapshot of branch `core/v1` at `e573a79` (2026-12-10) of the private development repository. It adds the multi-host gate harness (`scripts/gate/`) at commit `205208a`, the one the gate4 run recorded. The measured runs used earlier commits, and [CLAIMS.md](CLAIMS.md) names each one. Packaging changes for publication:

- **Removed:**
  - MP-SPDZ `Player-Data` folders under `artifacts/`. They held local loopback TLS keys and MAC key shares from small local runs.
  - Internal planning, product and grant documents.
- **Templated:**
  - Personal paths became placeholders or environment variables.
  - Cloud account settings: `GATE_HCLOUD_CONTEXT`, `GATE_HCLOUD_SSH_KEY`.
  - The git identity in the desktop push scripts: `LATAGG_GIT_EMAIL`.
- **Artifact checksums:** artifact files that contained local paths were rewritten, and their `SHA256SUMS` entries updated to match.
- **Older README:** the earlier aggregator README is kept as [docs/README-earlier-aggregator.md](docs/README-earlier-aggregator.md).

## Build

Toolchain: Rust 1.96.0 (pinned in `rust-toolchain.toml`), Python 3.10+, Go 1.25 for `integrations/cometbft`, and a C++ toolchain to build MP-SPDZ.

```bash
cargo build --all-features
cargo test --all-features                     # see "Tests" for the environment variable
cargo build --all-features --bins             # the Python tests call target/debug/latagg-checkpoint
python3 -m pip install cryptography           # the only third-party Python package the tests need
python3 -m unittest discover -s script_tests -p 'test_*.py'
```

MP-SPDZ is an external dependency, built at the pinned commit `6a2256e3`. `scripts/desktop/install.sh` fetches it, applies `mpc/mp-spdz-patches/` and builds the parties. It targets Linux. On macOS, build MP-SPDZ at that commit by its own instructions and run `make atlas-party.x`. License and attribution: [mpc/NOTICE.md](mpc/NOTICE.md).

## Demo

```bash
MP_SPDZ_ROOT=/path/to/MP-SPDZ ./demo/run_committee_demo.sh
```

The demo runs a 3-seat committee (n = 2t+1, t = 1) on this machine:

1. Key generation, dealerless and inside the MPC.
2. One ML-DSA-65 signing of a checkpoint message inside the MPC, rejection sampling included.
3. Certificate assembly and `latagg-checkpoint verify`.
4. An independent check with RustCrypto `ml-dsa`.
5. A tampered certificate and a tampered message, both of which must be rejected.

It is semi-honest ATLAS on one host. It is not malicious-with-abort, not multi-host and not on a chain. Tested for this release on macOS (arm64): PASS in 234 s, 6 signing attempts, 3,309-byte signature. That run used a local MP-SPDZ build at `6a2256e3` carrying local modifications (the malicious ATLAS party files added). A build from unpatched upstream `6a2256e3` with only `make atlas-party.x` was not tested: unverified. The demo is not in CI because it needs an MP-SPDZ build and about 3 minutes of circuit compilation. The older verify-only demo of a committed signature is `./demo/run_demo.sh`.

## Local multi-epoch run

`integrations/dytallix/harness/local_run.py` builds everything from public sources (this repository and `DytallixHQ/dytallix` at `6886eb8`) in Docker, runs a 4-validator devnet and a member committee on one machine, optionally makes one member late or offline, and scores the run with `scripts/gate/gate_verdict.py`. Needs Docker with about 12 GB of memory; one signing attempt per window (`--parallel 1`) is the most that compiles in that. Results and limits: `data/local-2026-12-11/README.md`.

```bash
python3 integrations/dytallix/harness/local_run.py --out RUN --parallel 1 --epochs 4
python3 integrations/dytallix/harness/local_summary.py RUN --markdown
```

## Tests

The 3 Go cross-check tests in `tests/dytallix_opening.rs` build `integrations/dytallix/votecheck` against the Dytallix CometBFT fork, which is public at `DytallixHQ/dytallix` commit `6886eb8`:

```bash
git clone --depth 1 --branch towers/public-hooks https://github.com/DytallixHQ/dytallix.git /abs/path/dytallix
DYTALLIX_REPO=/abs/path/dytallix cargo test --all-features
```

Without a checkout, set `DYTALLIX_SKIP_GO=1`. Those 3 tests then print SKIPPED and check nothing.

## Layout

| Path | What |
|---|---|
| `src/` | Rust: certificate formats (`pos/`, `checkpoint.rs`), the `latagg-checkpoint` CLI, the reference signer and the earlier threshold research API |
| `scripts/committee_signing/` | Member daemon, coordinator, sessions, handover, custody, re-key producer, tower certifier, Python ML-DSA-65 reference |
| `mpc/` | MP-SPDZ signing programs, the malicious ATLAS extension, MP-SPDZ patches |
| `integrations/` | CometBFT and Dytallix integration |
| `scripts/desktop/`, `scripts/gate/` | One-host sweep and multi-host gate harnesses |
| `data/local-2026-12-11/` | Local multi-epoch runs from the public harness (one machine, not comparable to gate4) |
| `docs/core/CERTIFICATE-V2.md` | Certificate format specification |
| `docs/cryptography/`, `docs/evidence/`, `docs/audit/` | Design notes, evidence methodology, threat model. Internal and unreviewed |
| `artifacts/` | Committed evidence the tests read |
| `formal/lean/` | Lean development for this code. The paper's Lean libraries are at `../lean/` and `../lean-games/` |

## License

MIT, see [LICENSE](LICENSE). MP-SPDZ-derived code keeps the MP-SPDZ BSD 3-Clause license: see [mpc/NOTICE.md](mpc/NOTICE.md).
