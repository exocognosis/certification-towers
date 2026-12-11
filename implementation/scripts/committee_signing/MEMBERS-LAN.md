# Run kit: separated committee members on two hosts (Mac + desktop, LAN)

**Status: not run.** On one Mac, separated members (`member.py`, one per validator, each in its own state directory, talking over loopback TLS) have signed at n = 3 and n = 7. This kit runs the same thing across two machines.

**What a pass shows, and its limits:** malicious-with-abort, dealerless key, separated members on two hosts over a LAN. It is not the MVP's Phase 1 gate, which needs 255 seats, at least 3 hosts and 50 ms of delay. It is the first time:
- members run on different machines;
- arm64 macOS and x86-64 Linux MP-SPDZ builds talk to each other;
- members compiled on different machines must produce identical program hashes.

## Layout

| Host | Runs |
|---|---|
| Mac | the coordinator (`run_committee_signing.py --members`), member 0, member 2 |
| Desktop (WSL2 Ubuntu) | member 1, reached over ssh |

Validators 0, 1 and 2 have equal power. With S = 3 every member holds one seat (n = 3). Rerun with powers 3,2,2 and S = 7 for n = 7, then 21,21,21 and S = 63 for n = 63.

These are development validators: `latagg-checkpoint dev-keygen` keys, signed by `members_dev.py`.

## 1. Same code on both hosts

Both hosts need the same commit of branch `mvp/phase1-networked-committee`. The desktop also needs MP-SPDZ `6a2256e` with the overlay. The coordinator refuses to start if the members' compiled programs differ, which is the check for version drift.

**Desktop.** If the branch is pushed:

```bash
gh api -H "Accept: application/vnd.github.raw" "repos/exocognosis/lattice-aggregation/contents/scripts/desktop/install.sh?ref=<SHA>" | bash -s -- --ref <SHA> --no-sweep --no-evidence --no-churn
```

If it is not pushed, copy a bundle and use `--from-local`. On the Mac:

```bash
git -C ~/Developer/latagg-mvp-phase1 bundle create /tmp/phase1.bundle mvp/phase1-networked-committee
```

Then, in the desktop checkout:

```bash
cd ~/lattice-aggregation-desktop/repo && cargo build --all-features --bins
```

The members need `target/debug/latagg-checkpoint` for their own finality checks.

**Mac.** Use the worktree at `~/Developer/latagg-mvp-phase1`, with `cargo build --all-features --bins` and an MP-SPDZ build such as `~/Developer/mpspdz-mvp-phase1`.

## 2. Network: WSL2 must be reachable from the Mac

WSL2's default NAT hides it from the LAN. Choose one of these.

**Mirrored mode** (Windows 11 22H2 or later). Put this in `%UserProfile%\.wslconfig`:

```ini
[wsl2]
networkingMode=mirrored
```

Then run `wsl --shutdown` and reopen Ubuntu. WSL now shares the Windows LAN address.

Allow the party ports and sshd through the Hyper-V firewall. In an administrator PowerShell, run this, and check it against Microsoft's "WSL networking" page for your build:

```powershell
New-NetFirewallHyperVRule -Name latagg-members -DisplayName "latagg members" -Direction Inbound -VMCreatorId '{40E0AC32-46A5-438A-A0B2-2B479E8F2E90}' -Protocol TCP -LocalPorts 20000-20999,2222
```

**NAT with port proxy.** Use `netsh interface portproxy add v4tov4` for ports 20000–20999 and 2222, plus Windows Firewall inbound rules. This adds a hop and is slower to set up.

**Mac side.** The desktop's party connects to the Mac's parties. Either allow incoming connections for `malicious-atlas-party.x` when macOS asks, or add it under System Settings → Network → Firewall → Options.

**Check both directions before going further.** On the Mac, run `nc -l 20500`. Then, from WSL, run `nc -vz <MAC_IP> 20500`. Repeat with the roles swapped.

## 3. ssh from the Mac to member 1, confined to member.py

In WSL, set `Port 2222` in `/etc/ssh/sshd_config`, then run `sudo service ssh start`.

On the Mac, add a host alias in `~/.ssh/config`:

```
Host latagg-desktop
  HostName <DESKTOP_IP>
  Port 2222
  User <wsl user>
```

In WSL, `~/.ssh/authorized_keys` gets one line. The forced command lets the coordinator run only member.py's six commands:

```
command="python3 /home/<user>/lattice-aggregation-desktop/repo/scripts/committee_signing/member.py --config /home/<user>/members/member-1.json --ssh",no-port-forwarding,no-agent-forwarding,no-pty ssh-ed25519 AAAA... coordinator
```

Check it from the Mac:

```bash
echo '{}' | ssh latagg-desktop member.py rm -rf /
```

The reply must be `{"error": "unknown command ..."}`, with exit status 2.

## 4. Configuration

On the Mac:

```bash
cd ~/Developer/latagg-mvp-phase1
python3 scripts/committee_signing/members_dev.py setup ~/members-lan --powers 1,1,1 --seats 3 \
  --mpspdz ~/Developer/mpspdz-mvp-phase1 --address <MAC_IP> --address-of 1=<DESKTOP_IP> \
  --ports 20000-20999 --remote 1=latagg-desktop:/home/<user>/members/member-1.json
```

Copy `~/members-lan/member-1.json` and `~/members-lan/validator-set.json` to `/home/<user>/members/` on the desktop. In that copy of `member-1.json`:
- set `"mpspdz"` to the desktop's MP-SPDZ directory (for example `/home/<user>/lattice-aggregation-desktop/mp-spdz`);
- set `"state"` to `/home/<user>/members/state`.

With S = 3 and N = 3, the floor rule's S > 3N guarantee does not hold. `setup` therefore turns off `require_floor_guarantee`, and this is a test committee.

Peer certificates are relayed, not pinned. The reply prints `peer certificates NOT pinned`. Pinning needs a registry and comes in Phase 4.

## 5. Run one epoch

Start the coordinator on the Mac:

```bash
python3 scripts/committee_signing/run_committee_signing.py --members ~/members-lan/members.json --parties 3 \
  --service-dir ~/members-lan/svc --chain-id members-dev-chain --epoch 0 \
  --validator-set ~/members-lan/validator-set.json --port 20000 --port-max 20999 \
  --report ~/members-lan/report.json 2>&1 | tee ~/members-lan/service.log
```

Wait for `epoch 0: serving`. Then, in a second terminal, submit three requests: a valid checkpoint, a checkpoint with too few votes (it must be refused), and the rotation that ends the epoch:

```bash
python3 scripts/committee_signing/members_dev.py submit ~/members-lan ~/members-lan/svc 000-checkpoint checkpoint 100 --signers 0,1,2
```

```bash
python3 scripts/committee_signing/members_dev.py submit ~/members-lan ~/members-lan/svc 001-checkpoint checkpoint 200 --signers 0
```

```bash
python3 scripts/committee_signing/members_dev.py submit ~/members-lan ~/members-lan/svc 009-rotation rotation c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1 --signers 0,1,2
```

Then check the log independently:

```bash
target/debug/latagg-checkpoint verify-log --chain-id members-dev-chain --genesis-epoch 0 --genesis-key $(cat ~/members-lan/svc/public_key.hex) --item $(cat ~/members-lan/svc/out/000-checkpoint.cert) --item $(cat ~/members-lan/svc/out/009-rotation.cert)
```

**Pass:**
- the log is valid, with 1 certificate and 1 rotation;
- `001-checkpoint` is refused by the members' own finality check;
- every member's `state/epoch-0/state.json` says `scrubbed`;
- `Persistence/` and the `Memory-*`, `Input-*` and `.key` files are gone from every work directory.

## 6. Then, in order

1. **n = 7 and n = 63.** Repeat sections 4 and 5 with `--powers 3,2,2 --seats 7`, then `--powers 21,21,21 --seats 63`. At n = 63 the Mac holds 42 parties: compare its wall time with the single-host numbers.
2. **Delay.** On the desktop, delay only the traffic to the Mac (one-way, desktop to Mac):

   ```bash
   sudo tc qdisc add dev eth0 root handle 1: prio && sudo tc qdisc add dev eth0 parent 1:3 handle 30: netem delay 25ms && sudo tc filter add dev eth0 protocol ip parent 1:0 prio 3 u32 match ip dst <MAC_IP>/32 flowid 1:3
   ```

   Check it with `ping <MAC_IP>`: the RTT should rise by about 25 ms. In mirrored mode, confirm that `eth0` is the LAN interface (`ip route`). Remove the delay afterwards:

   ```bash
   sudo tc qdisc del dev eth0 root
   ```

3. **Equivocation across hosts.** In the desktop's `member-1.json`, set `"test": {"equivocate": true}`. The MPC must abort with "committee members disagree on the message" before any `attempt N:` line.

## Record

Keep these:
- `report.json`, `service.log` and `svc/out/*`;
- each member's `state/epoch-0/mp-spdz/logs/` (public outputs only).

Then collect:
- rounds, MB per party and wall seconds per phase (`report.json`, `measurements`);
- the program hashes in `report.json` → `keygen.programs`, which both hosts agreed on;
- any failure, with the member's error line.

## If something fails

| Symptom | Cause |
|---|---|
| `members compiled different <prog>` | Different repo commit, MP-SPDZ commit or overlay. Compare `Programs/Schedules/<prog>.sch` and `Bytecode/<prog>-0.bc` between the hosts' work directories. |
| `Server-side handshake ... failed` | Certificate hash links are missing, or ports are blocked. The member rebuilds the hash links itself. Check section 2 with `nc`. |
| `ports ... are outside` | The coordinator's `--port`/`--port-max` don't fit every member's `port_min`/`port_max`. |
| ssh `unknown command` | The forced command is set, but the coordinator called something other than member.py's commands. |

## Recovery and known devnet gaps (Plan 2 Task 8)

- **Start-up self-check.** `member.py --config C self-check` with `{"epoch": E}` serves only while
  the member still holds key shares (stage `keyed`) for a key its own node's `/tower/keys` shows as
  current or pending. Anything else, including an unreachable node or a malformed reply, is
  refused. A key mismatch is logged as `RECOVERY_KEY_MISMATCH`.
- **A lost member means no signing.** Each member launches exactly its own parties with `-N n`,
  and every party connects to all n. With one seat holder absent, the others' parties time out
  and nothing advances (`LiveMissingMemberTest`). A lost share can't be rebuilt: there is no
  reshare (P2-HAND). Recovery is a governance re-anchor: fresh keygen, then `SetCommitteeKey`.
- **LA-21: shares are unencrypted at rest** (`Persistence/Transactions-*P<i>.data`). Since Task 8
  step 0 they are scrubbed only on a deliberate stop, or once the next key is in force on the
  member's own node. On the devnet a share can stay on disk up to one epoch past its key's life.
  This is recorded, not fixed.

### Governance re-anchor runbook (Task 8b)

Moved to [OPERATOR-REANCHOR.md](OPERATOR-REANCHOR.md) (P2-R79).
