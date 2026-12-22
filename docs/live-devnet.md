# Live devnet (Helsinki)

**Status: development devnet, set up 2026-12-22. Four validators on one server and a 15-seat committee whose members all run on one other server, in one data centre. A demonstration, not a decentralised deployment. Not the configuration of the published runs. As of the first commit of this page the chain is running and the committee is being set up; no certificate yet.**

This page describes the devnet now running Certification Towers on Hetzner Cloud in Helsinki (hel1), and how to read its telemetry from a terminal.

## Architecture

| Role | SSH name | Hetzner type | Cores / memory | Cost (gross) | What runs there |
|---|---|---|---|---|---|
| Chain | `heldev-chain` | cx33 | 4 shared / 8 GB, plus 8 GB swap | €0.016/h | Dytallix devnet: 4 validators, each with its RPC adapter on loopback |
| Committee | `heldev-committee` | cx43 | 8 shared / 16 GB, plus 16 GB swap | €0.030/h | MP-SPDZ and the 15-seat committee: keygen, then one certificate per epoch |

**Chain**
- Built from [`DytallixHQ/dytallix@6886eb8`](https://github.com/DytallixHQ/dytallix/tree/towers/public-hooks), the same commit as the gate4 and gate48 runs.
- Epoch length 5,500 blocks, at about 1.28 s per block.
- At block 25,000 a service on the chain server stops the chain, keeps its status log, wipes it and starts a fresh chain from block 0. A service on the committee server sees the reset and starts a new committee on the fresh chain. Neither needs an operator.

**Committee**
- 15 seats, all on one host.
- One signing attempt at a time (`--parallel 1`), with 700-block attempt windows.
- The MPC programs are compiled on the committee server itself.
- The members reach their validators' adapters through SSH tunnels restricted to those ports. No RPC port is open to the internet.

**Differences from the published runs (gate4, gate48)**

| | Published live runs | This devnet |
|---|---|---|
| Seats | 60 | 15 |
| Member hosts | Two data centres (fsn1 and ash, 49.7 ms one-way) | One server |
| Parallel attempts | 4 | 1 |
| Server type | ccx33 (dedicated cores) | cx43 (shared cores) |

Expect slower certificates. Report any number from this devnet with these limits next to it.

## Public telemetry (anyone, no account)

Each server serves read-only snapshots of its status over plain HTTP. They are rewritten every 30 s by a root service. The web server runs as an unprivileged user and executes nothing per request.

```bash
curl http://46.62.244.174/devnet
```

```bash
curl http://46.62.244.174/devnet.json
```

```bash
curl http://2.30.133.80/committee
```

```bash
curl http://2.30.133.80/committee.json
```

To follow the chain live:

```bash
watch -n 30 curl -s http://46.62.244.174/devnet
```

The README's [See Certification Towers in action](../README.md#see-certification-towers-in-action) section explains each field.

These addresses are valid until the servers are deleted, scheduled for 29 December 2026. Hetzner may then reassign them to someone else, so they will be removed from this page at teardown. The endpoint scripts are [`status-http`](../implementation/scripts/gate/telemetry/status-http) and [`status-publish`](../implementation/scripts/gate/telemetry/status-publish).

## What runs by itself

Every service below runs under systemd on the servers, so the devnet needs no operator and no laptop.

| Server | Service | What it does |
|---|---|---|
| Chain | `devnet` container, restart policy `unless-stopped` | The four validators. It comes back after a reboot |
| Chain | `devnet-reset` ([`reset_at.sh`](../implementation/scripts/gate/telemetry/reset_at.sh)) | At block 25,000: keeps the status log in `/root/devnet/run1`, wipes the chain and starts a fresh one from block 0. It fires once |
| Committee | `committee-autorestart` ([source](../implementation/scripts/gate/telemetry/committee-autorestart)) | Reads node 0's height every 60 s. If the height drops by more than 100 blocks (a reset), it waits for the fresh chain and checks that the chain ID and validators are unchanged. It then archives the old run under `/root/archive`, stops the old committee and starts a new one, which runs a new dealerless keygen and key rotation. If the fresh chain differs, it logs that to `/var/log/committee-autorestart.log` and leaves the committee alone |
| Both | `status-publish`, `status-http` | The public read-only snapshots described above |

Not automatic:
- **Committee after a reboot.** If the committee server reboots, the committee does not resume by itself.
- **Server deletion.** The deletion timer runs on the operator's machine. If it stops early, the servers keep running until someone deletes them.

## Operator telemetry (SSH)

Operators with an SSH key authorised on the servers can run the same summaries directly.

Add both names to `~/.ssh/config` once, with the addresses from the operator:

```
Host heldev-chain
  HostName <chain server address>
  User root
Host heldev-committee
  HostName <committee server address>
  User root
```

### Chain

The summary prints each validator's height and block time, the block rate, the tower's certified height and key, memory, CPU and disk, and the reset watcher:

```bash
ssh heldev-chain devnet-status
```

To compute the block rate over the last 200 status rows:

```bash
ssh heldev-chain devnet-status -n 200
```

To follow the raw status log (one JSON row every 30 s: heights and tower status):

```bash
ssh heldev-chain tail -f /root/devnet/work/devnet-status.jsonl
```

The RPC endpoints are on loopback, so query them through SSH:

```bash
ssh heldev-chain curl -s 127.0.0.1:28800/status
```

Nodes 0 to 3 listen on ports 28800 to 28803. The adapter answers `status`, `validators`, `health`, `block`, `blockchain`, `abci_info` and `commit`.

### Committee

The summary prints the harness log, bootstrap state, each member's last certified checkpoint and lag, the attempt outcomes, memory and swap, and MPC processes:

```bash
ssh heldev-committee committee-status
```

To follow the harness log (keygen, key rotation, daemons):

```bash
ssh heldev-committee tail -f /root/gate-run/certifier.log
```

To follow one member's checkpoint metrics:

```bash
ssh heldev-committee tail -f /root/gate-run/committee-work/committee/metrics-member-0.jsonl
```

### From the operator's machine

With the fleet state on the operator's machine, the fleet tools read the addresses themselves:

```bash
python3 implementation/scripts/gate/devnet_fleet.py status heldev
```

To copy both servers' logs and metrics into `~/Developer/sim-results/gate-fleet/heldev/out/`:

```bash
python3 implementation/scripts/gate/devnet_fleet.py collect heldev
```

The two summary commands are in [`implementation/scripts/gate/telemetry/`](../implementation/scripts/gate/telemetry/). They are installed on the servers as `/usr/local/bin/devnet-status` and `/usr/local/bin/committee-status`.

## How it was set up

The fleet tools are in [`implementation/scripts/gate/`](../implementation/scripts/gate/). Set `GATE_HCLOUD_CONTEXT` and `GATE_HCLOUD_SSH_KEY` first.

```bash
fleet.py up heldev --locations hel1 --type cx33 --ttl-hours 168
devnet_fleet.py validators-provision heldev --dytallix <dytallix checkout at 6886eb8>
devnet_fleet.py devnet-start heldev --epoch-length 5500
fleet.py add heldev --location hel1 --type cx43 --role members
fleet.py provision heldev --swap-gb 16
devnet_fleet.py configure heldev --seats 15 --place 0,0,0,0 --parallel 1 --attempt-blocks 700
devnet_fleet.py run heldev
```

The committee server runs development commit `1693ea4`, with the gate scripts at `205208a`. That is not the `implementation/` snapshot (`e573a79`). `1693ea4` adds one log line per signing attempt.

Notes on the steps:
- The `up` and `validators-provision` steps create and build the chain server.
- The fleet record was then renumbered so the committee server is host 0, because `run` starts the certifier on host 0.
- `up` starts a watchdog that deletes both servers after 168 hours.
