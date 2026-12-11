# Contributing

Thanks for helping improve Lattice Aggregation.

This repository is a research scaffold for threshold post-quantum signature aggregation. Contributions are welcome, but cryptographic claims need to stay exact and test-backed.

## Development

The toolchain is pinned in `rust-toolchain.toml`. Before opening a pull request, run the same checks CI runs (`.github/workflows/ci.yml`):

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --all-features -- -D warnings
cargo test --all-features
python3 -m unittest discover -s script_tests -p 'test_*.py'
```

Several tests pin documentation wording. `tests/proof_documentation_manifest.rs` and `tests/publication_claims_manifest.rs` check that public documents keep their claim boundaries and that local Markdown links resolve. If you change a claim, update the claim and its test together.

To refresh the committed hypothesis assessment after a change that affects evidence or claims:

```sh
python3 scripts/assess_lattice_hypothesis.py --out artifacts/hypothesis/latest --offline
```

## Pull Request Expectations

- Keep changes focused and explain the protocol or integration behavior being changed.
- Add or update tests for validation rules, transcript changes, state transitions, and wire-format behavior.
- Update docs when a change affects threat model, audit surface, feature gates, or production-readiness claims.
- Do not describe simulated signatures as real ML-DSA signatures.
- Label every scale statement with a measurement class from [related-work-scaling.md](docs/cryptography/related-work-scaling.md) (`measured_real_execution`, `network_emulated_execution`, `analytical_model`, or `research_target`).
- Classify review records with the terms in [docs/reviews/README.md](docs/reviews/README.md). Internal or AI-assisted analysis is not independent external review.
- Avoid adding dependencies to cryptographic or consensus-critical paths without explaining the trust and maintenance tradeoffs.

## Cryptography Review Bar

Changes touching cryptographic boundaries should identify:

- which assumptions changed
- which transcript fields are bound
- which inputs are attacker-controlled
- which outputs are deterministic test artifacts versus production cryptographic outputs
- which tests or review notes cover the change
