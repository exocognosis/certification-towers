#!/usr/bin/env python3
"""What one MP-SPDZ round costs under network latency.

    measure_round_cost.py --mpspdz DIR --delay-ms D [--parties N] [--protocol X] [--results PATH]
    measure_round_cost.py --analyze [--results PATH]

The first form runs committee_round_probe.mpc at two chain lengths, several
times each, under the loopback delay that loopback_delay.sh has set, and
appends the wall times and MP-SPDZ's round counts to the results file. D is
only a label; this script changes no system setting. The second form fits:
- per delay, the time per round counted by MP-SPDZ, from the difference
  between the two lengths, which cancels start-up and TLS set-up;
- across delays, that time as a + b * delay, where b is the cost of one
  counted round in units of the one-way delay (1 means a round costs one
  network delay, 2 a round trip);
- the projected time of a signing attempt.

sweep.sh runs the whole measurement, calling sudo only for the delay.
"""
import argparse
import json
import os
import pathlib
import re
import statistics
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
PROBE = "committee_round_probe"
SHORT, LONG = 20, 120
REPEAT = 3
PORT_LO, PORT_HI = 15000, 15999  # the range loopback_delay.sh delays
ATTEMPT_ROUNDS = {"atlas-party.x": 3248, "malicious-atlas-party.x": 3384}  # per attempt, measured


def run_probe(root, protocol, parties, length, port):
    env = {"DYLD_LIBRARY_PATH": f"{root}:{root}/local/lib", "LD_LIBRARY_PATH": f"{root}:{root}/local/lib",
           "PATH": "/usr/bin:/bin:/usr/sbin:/sbin"}
    prog = f"{PROBE}-{length}"
    t0 = time.time()
    procs = [subprocess.Popen([f"./{protocol}", "-N", str(parties), "-p", str(p), "-pn", str(port),
                               "-h", "localhost", prog], cwd=root, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
             for p in range(parties)]
    outs = [pr.communicate(timeout=3600) for pr in procs]
    wall = time.time() - t0
    if any(pr.returncode for pr in procs):
        raise RuntimeError(f"{prog} failed: {outs[0][1][-800:]}")
    text = outs[0][0] + outs[0][1]
    m = re.search(r"Data sent = [\d.e+]+ MB in ~(\d+) rounds", text)
    return wall, int(m.group(1)) if m else None


def measure(args):
    root = pathlib.Path(args.mpspdz).resolve()
    (root / "Programs" / "Source" / f"{PROBE}.mpc").write_text((HERE / f"{PROBE}.mpc").read_text())
    for length in (SHORT, LONG):
        subprocess.run([sys.executable, "compile.py", "-P", "8380417", PROBE, str(length)], cwd=root,
                       check=True, capture_output=True)
    if not (root / "Player-Data" / f"P{args.parties - 1}.pem").exists():
        subprocess.run(["Scripts/setup-ssl.sh", str(args.parties)], cwd=root, check=True, capture_output=True)
    port = PORT_LO + (os.getpid() % 40) * 20
    with open(args.results, "a") as out:
        for _ in range(REPEAT):
            for length in (SHORT, LONG):
                if port + args.parties > PORT_HI:
                    port = PORT_LO
                wall, rounds = run_probe(root, args.protocol, args.parties, length, port)
                port += args.parties + 16
                row = {"delay_ms": args.delay_ms, "protocol": args.protocol, "parties": args.parties,
                       "length": length, "wall_s": round(wall, 3), "rounds": rounds}
                out.write(json.dumps(row) + "\n")
                print(json.dumps(row), flush=True)


def analyze(args):
    rows = [json.loads(line) for line in open(args.results) if line.strip()]
    groups = {}
    for r in rows:
        groups.setdefault((r["protocol"], r["parties"], r["delay_ms"]), {}).setdefault(r["length"], []).append(r)
    per_delay = {}
    for (protocol, parties, delay), by_length in sorted(groups.items()):
        if SHORT not in by_length or LONG not in by_length:
            continue
        wall = {k: statistics.median(r["wall_s"] for r in v) for k, v in by_length.items()}
        rounds = {k: statistics.median(r["rounds"] for r in v) for k, v in by_length.items()}
        extra_rounds = rounds[LONG] - rounds[SHORT]
        per_round = (wall[LONG] - wall[SHORT]) / extra_rounds
        per_delay.setdefault((protocol, parties), []).append((delay, per_round))
        print(f"{protocol} n={parties} delay {delay:>4} ms: {extra_rounds / (LONG - SHORT):.2f} counted rounds per "
              f"multiplication, {1000 * per_round:.2f} ms per counted round")
    for (protocol, parties), points in per_delay.items():
        if len(points) < 2:
            continue
        xs, ys = [p[0] for p in points], [1000 * p[1] for p in points]
        mx, my = statistics.mean(xs), statistics.mean(ys)
        b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        a = my - b * mx
        print(f"{protocol} n={parties}: time per counted round = {a:.2f} ms + {b:.2f} x one-way delay")
        rounds = ATTEMPT_ROUNDS.get(protocol)
        if rounds:
            for delay in (25, 50, 75, 150):
                print(f"  one-way delay {delay:>3} ms: a signing attempt ({rounds} rounds) takes about "
                      f"{rounds * (a + b * delay) / 60000:.1f} min in communication")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz")
    ap.add_argument("--delay-ms", type=float)
    ap.add_argument("--parties", type=int, default=3)
    ap.add_argument("--protocol", default="atlas-party.x")
    ap.add_argument("--results", default="round_cost.jsonl")
    ap.add_argument("--analyze", action="store_true")
    args = ap.parse_args()
    if args.analyze:
        analyze(args)
    else:
        if args.mpspdz is None or args.delay_ms is None:
            ap.error("--mpspdz and --delay-ms are required to measure")
        measure(args)


if __name__ == "__main__":
    main()
