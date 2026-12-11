# Operator runbook: governance re-anchor of the tower committee (Plan 2 Task 8b)

Moved out of MEMBERS-LAN.md (P2-R79). Background on recovery and the known devnet gaps stays in
[MEMBERS-LAN.md](MEMBERS-LAN.md#recovery-and-known-devnet-gaps-plan-2-task-8).

Use it when a share is lost (any member gone for good: P2-R65), when the committee froze on a
conflict, or when a key's one-rotation record (written at check time, Task 6) blocks a
different rotation. No member code is involved. `NODE` is a member's own node RPC
(CometBFT URI); `jq`-free one-liners are used so every host can run them.

1. **Confirm.** On each member's node:

   ```sh
   q() { curl -s "$NODE/abci_query?path=%22/tower/$1%22" | python3 -c 'import sys,json,base64;print(json.loads(base64.b64decode(json.load(sys.stdin)["result"]["response"]["value"])))'; }
   q status   # frozen, last_certified_epoch (null before any certificate), certified_height, key_id_hex
   q keys     # current_key_id_hex, current_effective_epoch, floor_epoch, pending, max_key_age_epochs
   curl -s "$NODE/status" | python3 -c 'import sys,json;print(json.load(sys.stdin)["result"]["sync_info"]["latest_block_height"])'
   ```

   Lag = latest_block_height - certified_height. There is no exported lag metric yet (Task 9's
   daemon exports it). A scheduler that cannot reach every seat ends with `"ended_by": "no quorum"`
   and `"quorum": {"ok": false, "error": ...}` in its report (Task 8a step 2). It keeps the shares,
   and its request stays in `inbox/`.
2. **Fresh dealerless keygen by the new committee** (P2-HAND: no reshare). Use a member-state epoch
   never used before (`E_NEW`) and the boundary height `H` whose validator set fixes the seats
   (P2-R66):

   ```sh
   python3 scripts/committee_signing/run_committee_signing.py --members members.json --parties N \
     --chain-id CHAIN --epoch E_NEW --finality dytallix --seats-height H --service-dir svc-E_NEW \
     --service-idle-timeout SECONDS
   ```

   The new key is `svc-E_NEW/public_key.hex` (1,952 bytes). Keep this service running until step 5:
   it signs nothing before its key shows on the nodes (quorum check), and a restart keygens again
   (resuming persisted shares is Task 9). So set `--service-idle-timeout` above the governance
   voting period.
3. **Submit `SetCommitteeKey { public_key, effective_epoch }`, class 3.** The node's rule is
   `set_committee_key` in `node/dytallix-fast-launch/node/src/governance_actions.rs` on the
   dytallix branch `towers/public-hooks` (checked at 8bb4738; dytallix main has no
   SetCommitteeKey). Refusals stage nothing:
   - `GOVERNANCE_TOWER_EPOCH` unless effective_epoch >= floor = max(last_certified_epoch + 1,
     or 0 while it is null; current_effective_epoch). `floor_epoch` from step 1 does not bound it;
   - `GOVERNANCE_TOWER_KEY_REUSED` if the key is the current or pending key, or ever had a span;
   - `GOVERNANCE_TOWER_KEY` unless the key is exactly 1,952 bytes;
   - `GOVERNANCE_TOWER_INACTIVE` on a chain without a tower section.

   On success the new key is current, with current_effective_epoch = effective_epoch, no pending
   key, floor_epoch = floor, and the freeze is lifted.
   **Command (private, P2-R78):** `dytallix-cli` has no class-3 change, so
   `scripts/committee_signing/set_committee_key.py` builds the action and has `dytallix-cli` do
   the rest. It needs `dytallix-cli` built from `towers/public-hooks` (`CLI` below; the installed
   `dytallix` 0.1.0 lacks `governance prepare/sign/submit`), a proposer account that has already
   spent once (ordinary v2) and a genesis whose governance section enables class 3. `NODE` must be
   your own node on a loopback `http://IP:PORT`:

   ```sh
   S=scripts/committee_signing/set_committee_key.py
   python3 -B $S prepare --node NODE --cli CLI --chain-id CHAIN --proposer ACCOUNT_ID_HEX \
     --public-key-hex-file svc-E_NEW/public_key.hex --effective-epoch E --gas-limit G \
     --maximum-fee-udrt F --out reanchor-E_NEW
   python3 -B $S sign --cli CLI --dir reanchor-E_NEW --wallet NAME   # passphrase on the terminal
   python3 -B $S submit --node NODE --cli CLI --dir reanchor-E_NEW   # dry run: rechecks only
   python3 -B $S submit --node NODE --cli CLI --dir reanchor-E_NEW --yes
   python3 -B $S status --node NODE --proposal-id N --public-key-hex-file svc-E_NEW/public_key.hex
   ```

   `prepare` and `submit` refuse the 1,952-byte, epoch and current/pending-key cases above, using
   the floor at that moment. The node checks the epoch and key reuse only when the proposal
   executes, after deposit and voting. A tower that is not frozen keeps certifying meanwhile, so
   pick `E` above the floor plus the voting period in epochs. "Ever had a span" cannot be queried:
   the script catches only a key that a rotation introduced. Submit soon after `prepare`, because
   the proposal takes the node's next proposal ID. Then use `dytallix-cli governance deposit`,
   `vote` and `show --proposal-id N`, as for any proposal; the script does not do these.
4. **Gap, not fork.** Epochs from last_certified_epoch + 1 to effective_epoch - 1 stay
   uncertified. Light clients see a gap. Check with `q status` that last_certified_epoch does not
   move during the pause.
5. **Self-check, then serve.** Once `q keys` shows the new key id (sha3-256 of the key bytes,
   lowercase) as `current_key_id_hex` (a re-anchored key is never pending), each member runs:

   ```sh
   echo '{"epoch": E_NEW}' | python3 scripts/committee_signing/member.py --config member.json self-check
   ```

   It must reply `{"serve": true, ...}`. The service's quorum check asks the same of every member
   before its first signing. Then scrub the old committee's shares on every surviving member. They
   never reach "new key in force" under their own rotation, so step 0 does not scrub them:

   ```sh
   echo '{"epoch": E_OLD, "when": "stop"}' | python3 scripts/committee_signing/member.py --config member.json scrub
   ```

The scripted drill (freeze or kill, `SetCommitteeKey`, self-check, certification resumes after
a gap) runs in Task 9's Docker harness.
