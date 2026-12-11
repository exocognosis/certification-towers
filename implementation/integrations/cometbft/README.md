# CometBFT reference integration

QuantumCore puts a post-quantum seal on an existing chain's finalized history, without changing its consensus. Here the chain is a **CometBFT localnet** (v0.38.26, kvstore application, 4 validators on one host); it is not a Cosmos SDK chain.

A signing committee certifies finalized CometBFT blocks with one standard ML-DSA-65 signature each. Every member checks finality itself, through its own validator node, before it contributes.

## What gets certified

| Certificate field | CometBFT value |
|---|---|
| `chain_id` | the chain id from genesis |
| `height` | block height |
| `block_hash` | the block's header hash, which is the `block_id.hash` of its commit |
| `validator_set_hash` | the header's `validators_hash` |
| `epoch` | the QuantumCore epoch; the validator set is fixed per epoch |

All of these are 32 bytes or fit the existing fields, so the certificate format (`LACC` v1) is unchanged.

## What each committee member checks

`qc-cometbft` is a small Go program built on CometBFT's own `types` and RPC client. A member runs it against **its own** node (`--member-rpc`), not the operator's.

- **Checkpoint** (`qc-cometbft verify`). The member checks all of the following:
  - the block at `height` hashes to `block_hash`;
  - its header names the epoch's `validators_hash`;
  - the validator set served for that height hashes to it;
  - validators holding more than 2/3 of the voting power signed the commit. This is CometBFT's `VerifyCommitLight`: ed25519 precommits over the canonical vote bytes.
- **Rotation** (`qc-cometbft verify-tx`). CometBFT never signs QuantumCore's rotation message, so a rotation is authorized by a finalized transaction, `qc-rotation=<sha256 of the rotation message>`. The member checks:
  - the commit for the block at `authorization_height`;
  - that the block's transactions hash to the header's `data_hash`;
  - that the transaction is among them.

A request that any member refuses is not signed. The committee's MPC also aborts unless every member entered the same message (see `docs/product/FEATURES.md`, LA-15).

## Honest framing

- **CometBFT finality is classical.** Members verify ed25519 signatures. The certificate itself is post-quantum, but its trust rests on two things:
  - the committee's honest majority;
  - the classical finality that members verified at signing time.
- **The PQ-native path is different.** For chains whose validators sign with ML-DSA, the epoch service checks ML-DSA validator votes instead (`--finality mldsa-votes`).
- **Members are simulated on one host.** The orchestrator runs every member's check and writes every member's MPC input. The check and the MPC agreement are real. Removing the operator from the members' inputs needs members on separate machines (roadmap).

## Run it

```bash
# 1. Build the pinned CometBFT and the helper (into ~/Developer/cometbft-bin)
GOBIN=$HOME/Developer/cometbft-bin go install github.com/cometbft/cometbft/cmd/cometbft@v0.38.26
(cd integrations/cometbft/qc-cometbft && go build -o $HOME/Developer/cometbft-bin/qc-cometbft .)

# 2. Run the end-to-end check (needs MP-SPDZ, as for tier 1)
python3 scripts/product/acceptance.py --mpspdz /path/to/MP-SPDZ --parties 3 \
    --cometbft-bin $HOME/Developer/cometbft-bin --only T2.cometbft
```

`localnet.py up|tx|down` starts, drives and stops the localnet on its own. Node `i` serves RPC on port `26657 + 100 i`.
