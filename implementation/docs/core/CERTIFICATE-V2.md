# Core certificate v2 (chain-agnostic)

Reference implementation: `src/pos/message.rs`. Tests: `tests/pos_core.rs`.

All integers are big-endian. `len16(x)` is a 2-byte length then `x`. Hash `H` is SHA3-256.

## Signed messages

The epoch committee signs one of these with ML-DSA-65 (FIPS 204, pure mode, empty context).

**Checkpoint certificate**
```
"core/checkpoint-certificate/v2" || len16(chain_id) || epoch:u64 || height:u64
  || len16(block_hash) || vset_hash:32 || key_id:32 || R:32
```

**Rotation**
```
"core/committee-rotation/v2" || len16(chain_id) || next_epoch:u64 || run_id:32
  || len16(next_public_key)
```

- `key_id = H(public_key)`.
- A rotation names the next epoch index and the key-setup run (paper Rule 3, W_adm = 1).
- `run_id = SHA3-256("core/key-setup-run/v1" || len32(chain_id) || index:u64 || mpc_epoch:u64
  || rho)`, all big-endian: public values every member of the run holds (`rho` is opened fresh by
  each coin; a member's own run count is left out, as it can differ after a crash). The member daemon records it at keygen and signs a
  rotation, or authorises a new key, only for a key set up for exactly `next_epoch`
  (`scripts/committee_signing/member.py`, `check_rotation` and `authorise`). Dytallix's on-chain `committee-rotation/v1` names the index but not the
  run id; only v2 carries it.
- Key-setup admission (paper Rule 2, n_rec = 0) is member-side: a per-index ledger
  (`state/key-setup-ledger.json`) caps runs at R_key across MPC epochs, admits only an index above
  every key the chain holds, and closes an index once its key is adopted.

## Validator-set hash

```
vset_hash = H("core/validator-set/v2" || N:u64
  || for each validator in canonical order:
       weight:u64 || len16(scheme) || scheme || len32(public_key) || public_key)
```

## Vote root R

`R` is a binary Merkle tree over the N positions of the validator set. It is padded to the next power of two with absent leaves. Its shape is fixed by N alone.

```
leaf(i)   = H(0x00 || i:u64 || len32(sign_bytes) || sign_bytes || signature)   # vote present
leaf(i)   = H(0x00 || i:u64 || "core/absent")                                  # no vote
node(l,r) = H(0x01 || l || r)
```

An opening of position `i` is its sibling digests, bottom first. Its length must be `log2(width)`.

## Vote set V_h (what each member checks from its own node)

| Mode | Chains | V_h | Final once |
|---|---|---|---|
| recorded | per-validator signatures recorded on the finalized block (CometBFT commit, GRANDPA justification) | the recorded votes for `h` | `h+1` is final |
| carried | aggregated or no recorded votes (BLS QCs, longest-chain PoS, subsampled voting) | dedicated checkpoint votes included in blocks `h+1..=h+D` | `h+D` is final |

A member enters the message only if all of the following hold:
- every vote verifies under its validator's key;
- every vote approves the finalized block at `h`;
- carried votes lie in the window;
- the voters hold more than 2W/3.

Conflicting votes from one validator are evidence, not quorum.

## Re-anchor (Rule 4, re-key by commit)

```
"core/re-anchor/v2" || len16(chain_id) || epoch:u64 || previous_key_id:32 || len16(new_public_key)
```

- Used when epoch `epoch`'s committee key is lost before its rotation: a block carries this
  message, and the validators' own commit over that block (more than 2W/3 of their own
  signatures, checked exactly like a checkpoint vote set) anchors `new_public_key` from `epoch`.
- `src/pos/reanchor.rs` `verify_reanchor`: refused unless the block carries exactly this message,
  no other re-anchor for the same chain, and its commit checks. `ChainAdapter::block_payloads`
  serves the block's payloads from the member's own node; an inclusion proof against the
  header is per adapter.
- Not built yet: the CometBFT adapter's payload source (a governance text proposal or a memo
  transaction), the audit agent's rule that never prunes a re-anchor commit, and the Cosmos drill.
