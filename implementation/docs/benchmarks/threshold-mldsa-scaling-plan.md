# Threshold ML-DSA Scaling Experiment Plan

Status: experiment specification. Date: 2026-09-21.

## Objective

Measure the practical scaling boundary of standard-verifier-compatible
threshold ML-DSA for a large and changing validator population.

The 6,667-of-10,000 configuration is a research target. It is not a current
execution claim.

## Candidate Topologies

Measure these topologies before selecting an architecture:

1. Full-quorum threshold signing.
2. A randomly selected and epoch-rotated committee.
3. A hierarchical design with documented trust and failure boundaries.

Committee signing is a candidate and fallback. It is not the predetermined
endpoint.

## Execution Stages

1. Reproduce the committed small-scale baseline.
2. Run the largest real single-host configurations that the host supports.
3. Run 8, 16, 32, and 64 parties on isolated hosts or a documented testbed.
4. Use network emulation for latency, loss, and bandwidth sensitivity.
5. Use an analytical model above the executed range.
6. Attempt larger real configurations only after the prior stage passes its
   resource and correctness gates.

Do not describe an analytical model as a real execution.

## Required Measurements

Record these values for each run:

- Party count and threshold.
- Topology and adversarial assumption.
- Online and offline rounds.
- Per-party and total bytes sent and received.
- Wall-clock and online signing latency.
- CPU time and peak memory for each role.
- Preprocessing and setup cost.
- Accepted and rejected attempt counts.
- Retry and timeout behavior.
- Failure cause and recovery action.
- Key-generation, refresh, and validator-churn cost.
- Consensus deadline and block-cadence margin.

## Evidence Requirements

Each result must bind:

- Source commit and dependency versions.
- Host and network configuration.
- Exact command and configuration.
- Raw logs and checksums.
- Public key, message, and signature digests.
- Independent standard-verifier result.
- Claim class from `related-work-scaling.md`.

## Decision Gates

Define numerical limits for latency, bandwidth, memory, failure rate, and
consensus cadence before the test campaign starts. A topology passes only if it
meets all defined limits and its security assumptions remain acceptable.

If full-quorum signing fails, record the first failed limit. Then compare the
committee and hierarchical candidates against the same limits. Do not select a
committee only because the full-quorum target is difficult.

## Security Boundary

Scaling results do not close dealerless distributed key generation, secure
distributed rejection sampling, selective-abort resistance, partial
contribution soundness, threshold unforgeability, or external review gates.
