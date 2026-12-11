#!/usr/bin/env python3
"""Ship member 0's compiled programs to a precompiled member's host (DEVELOPMENT ONLY).

Runs on fleet host 0 during a gate run. member.py writes PROG.stamp only after a compile
finishes, so a stamp marks a complete program. For every new or changed stamp under
SRC/epoch-*/mp-spdz/Programs/Schedules, this streams PROG-*.bc, PROG.sch and, last, PROG.stamp
as a tar to DEST, an ssh alias whose key may only run `tar x` into the member's precompiled
directory. The receiving member waits for the stamp, then hashes the files itself.

  push_programs.py --src /root/gate-run/member-0-state --dest gate-push-x0 [--interval 2]

Exits when no process matching --while (default scripts/gate/rehearsal.py; step 5's
devnet_fleet.py passes certifier.py) has run for 30 s.
"""
import argparse
import pathlib
import subprocess
import time


def running(pattern):
    return subprocess.run(["pgrep", "-f", pattern], capture_output=True).returncode == 0


def push(sched, prog, dest):
    code = sched.parent / "Bytecode"
    tapes = sorted(p.name for p in code.glob(f"{prog}-*.bc"))
    tar = subprocess.Popen(["tar", "czf", "-", "-C", str(code), *tapes,
                            "-C", str(sched), f"{prog}.sch", f"{prog}.stamp"], stdout=subprocess.PIPE)
    r = subprocess.run(["ssh", "-o", "BatchMode=yes", dest, "push"], stdin=tar.stdout, capture_output=True, text=True)
    tar.stdout.close()
    tar.wait()
    return tar.returncode == 0 and r.returncode == 0, r.stderr.strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--src", required=True)
    ap.add_argument("--dest", required=True)
    ap.add_argument("--interval", type=float, default=2)
    ap.add_argument("--while", dest="while_", default="scripts/gate/rehearsal.py",
                    help="keep pushing while a process matching this pgrep -f pattern runs")
    a = ap.parse_args()
    src, sent = pathlib.Path(a.src), {}
    idle_since = None
    while True:
        for stamp in src.glob("epoch-*/mp-spdz/Programs/Schedules/*.stamp"):
            prog, content = stamp.stem, stamp.read_text()
            if sent.get(prog) == content:
                continue
            ok, err = push(stamp.parent, prog, a.dest)
            print(time.strftime("%T"), "pushed" if ok else "FAILED", prog, err, flush=True)
            if ok:
                sent[prog] = content
        if running(a.while_):
            idle_since = None
        else:
            idle_since = idle_since or time.time()
            if time.time() - idle_since > 30:
                return
        time.sleep(a.interval)


if __name__ == "__main__":
    main()
