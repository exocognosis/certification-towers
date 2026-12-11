# What one MPC round costs under network latency

A signing attempt takes about 3,400 rounds, as counted by MP-SPDZ. These
scripts measure what one counted round costs when the network adds a one-way
delay, so the attempt's time can be projected for a real network.

- `committee_round_probe.mpc`: a chain of dependent multiplications.
- `measure_round_cost.py`: runs the probe at two chain lengths, under the
  current delay, and fits the time per counted round (`--analyze`).
- `loopback_delay.sh`: adds or removes a one-way delay on loopback TCP ports
  15000-15999 with macOS dummynet. It needs root, and you run it yourself.
- `sweep.sh`: runs the probe at 0, 10, 25 and 50 ms, calling `sudo` for each
  delay, then analyses. It removes the delay when it ends.

```bash
./sweep.sh <MP-SPDZ dir> round_cost.jsonl atlas-party.x
```

At no delay, ATLAS takes 2 counted rounds per multiplication: shares go to the
king and the value comes back. On Linux, `tc qdisc ... netem delay` does what
`loopback_delay.sh` does.
