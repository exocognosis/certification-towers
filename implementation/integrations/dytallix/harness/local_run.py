#!/usr/bin/env python3
"""One-machine Certification Towers run from public sources: a Dytallix devnet plus the committee.

DEVELOPMENT ONLY. Needs Docker, git and Python 3 on the host. Everything else is built in Docker:

  1. clones DytallixHQ/dytallix at --dytallix-commit (default 6886eb8, the chain behind gate4)
     and builds its tower end-to-end image and binaries (node/scripts/run_tower_e2e.py --build-only);
  2. builds this implementation's committee image on top of it (build_image.sh: MP-SPDZ at the
     pinned commit, latagg-checkpoint), from this checkout's committed HEAD;
  3. starts the four-validator devnet (devnet.py, in the e2e image) and, in a second container
     on the same network, the committee (certifier.py --devnet: seats, dealerless keygen,
     handover, one tower-certifier daemon per validator), every member reading its own node;
  4. optionally injects a fault by pausing one member's daemon (SIGSTOP / SIGCONT):
       --late M:SECONDS        member M is SECONDS late at every tower epoch boundary
       --offline M:EPOCH:SECONDS  member M is gone for SECONDS from boundary EPOCH on, once
  5. stops once --epochs tower epochs after the handover are certified (or --hours pass), then
     scores the chain's status trail with scripts/gate/gate_verdict.py, the gate4 verdict.

One host, no WAN: latencies are not comparable to the multi-host gate runs. Output (--out):
run.json (every parameter and pinned commit), devnet-status.jsonl, verdict.json, member configs
and attempt logs, docker logs.

  python3 integrations/dytallix/harness/local_run.py --out /tmp/towers-local --seats 15 \\
      --epoch-length 600 --attempt-blocks 140 --epochs 6
"""
import argparse
import json
import pathlib
import shlex
import subprocess
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
IMPL = HERE.parents[2]
NAME = "towers-local"            # the committee container (dyt-tower-certifier)
CHAIN = "towers-local-devnet"     # the devnet container (dyt-tower-e2e-build); NAME shares its network
DYTALLIX_URL = "https://github.com/DytallixHQ/dytallix.git"
DYTALLIX_COMMIT = "6886eb882a1617c4dc62c2bae638e5fcdaca5a49"
RUN = "/run/towers"  # in both containers: a Docker volume (the nodes' Unix sockets cannot live on a
VOLUME = "towers-local-run"  # macOS bind mount); copied to --out/run when the run ends


def sh(cmd, check=True, capture=False, **kw):
    print("+ " + (cmd if isinstance(cmd, str) else shlex.join(map(str, cmd))), flush=True)
    return subprocess.run(cmd, shell=isinstance(cmd, str), check=check, text=True,
                          capture_output=capture, **kw)


def dexec(cmd, detach=False, check=True, capture=False, container=NAME):
    return sh(["docker", "exec", *(["-d"] if detach else []), container, "bash", "-lc", cmd],
              check=check, capture=capture)


def build(a, out):
    src = out / "dytallix"
    if not (src / ".git").is_dir():
        sh(["git", "clone", "-q", "--filter=blob:none", DYTALLIX_URL, src])
    sh(["git", "-C", src, "checkout", "-q", a.dytallix_commit])
    sh([sys.executable, "-I", src / "node/scripts/run_tower_e2e.py", "--build-only", "--out", out / "e2e"])
    sh(["bash", HERE / "build_image.sh"])


def vread(path):
    """A file in the run volume, read through the devnet container ('' if absent)."""
    r = subprocess.run(["docker", "exec", CHAIN, "cat", f"{RUN}/{path}"], text=True, capture_output=True)
    return r.stdout if r.returncode == 0 else ""


def status_rows(out=None):
    rows = []
    for line in vread("devnet/work/devnet-status.jsonl").splitlines():
        try:
            rows.append(json.loads(line))
        except ValueError:
            pass
    return rows


def height(row):
    return max(v for v in row["heights"].values() if v is not None)


def pause(member, seconds, why):
    pattern = f"tower_certifier.py --config .*member-{member}.json"
    print(f"[fault] pausing member {member} for {seconds} s ({why})", flush=True)
    dexec(f"pkill -STOP -f {shlex.quote(pattern)}", check=False)
    time.sleep(seconds)
    dexec(f"pkill -CONT -f {shlex.quote(pattern)}", check=False)
    print(f"[fault] member {member} resumed", flush=True)


def fault_driver(a, out, length, first_epoch, stop, log):
    """Pauses a member's daemon at tower epoch boundaries, by the chain's height."""
    late = [int(x) for x in a.late.split(":")] if a.late else None
    off = [int(x) for x in a.offline.split(":")] if a.offline else None
    done = set()
    while not stop.is_set():
        rows = status_rows(out)
        if rows:
            e = height(rows[-1]) // length
            if late and e >= first_epoch and e not in done:
                done.add(e)
                log.append({"time": time.time(), "fault": "late", "member": late[0], "epoch": e, "seconds": late[1]})
                pause(late[0], late[1], f"late at boundary {e * length}")
            if off and e >= off[1] and "offline" not in done:
                done.add("offline")
                log.append({"time": time.time(), "fault": "offline", "member": off[0], "epoch": e, "seconds": off[2]})
                pause(off[0], off[2], f"offline from boundary {e * length}")
        stop.wait(2)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", type=pathlib.Path, required=True)
    ap.add_argument("--dytallix-commit", default=DYTALLIX_COMMIT)
    ap.add_argument("--no-build", action="store_true", help="reuse the images and --out/e2e already built")
    ap.add_argument("--seats", type=int, default=15)
    ap.add_argument("--epoch-length", type=int, default=600, help="blocks per tower epoch")
    ap.add_argument("--attempt-blocks", type=int, default=140, help="blocks per attempt window")
    ap.add_argument("--attempt-start-slack", type=int, default=6, help="as gate4")
    ap.add_argument("--max-attempts", type=int, default=64)
    ap.add_argument("--phase-timeout", type=int, default=3600, help="seconds per MPC phase, as gate4")
    ap.add_argument("--parallel", type=int, default=4, help="S attempts per MPC batch, as gate4")
    ap.add_argument("--kappa-max", type=int, default=None, help="member-side cap per mu (default 512)")
    ap.add_argument("--window-deadline", action="store_true", help="each phase ends with its attempt window")
    ap.add_argument("--block-seconds", type=float, default=None,
                    help="the devnet's block time, for --window-deadline (default: measured before setup)")
    ap.add_argument("--epochs", type=int, default=6, help="certified tower epochs to collect after the handover")
    ap.add_argument("--hours", type=float, default=12, help="stop after this long regardless")
    ap.add_argument("--late", default=None, help="M:SECONDS")
    ap.add_argument("--offline", default=None, help="M:EPOCH:SECONDS")
    a = ap.parse_args()
    out = a.out.resolve()
    (out / "run").mkdir(parents=True, exist_ok=True)

    if not a.no_build:
        build(a, out)
    head = sh(["git", "-C", IMPL, "rev-parse", "HEAD"], capture=True).stdout.strip()
    dirty = sh(["git", "-C", IMPL, "status", "--porcelain", "--", "."], capture=True).stdout.strip()

    sh(f"docker rm -f {NAME} {CHAIN} >/dev/null 2>&1", check=False)
    sh(f"docker volume rm -f {VOLUME} >/dev/null 2>&1", check=False)
    sh(["docker", "volume", "create", VOLUME])
    # the chain: the e2e image, with the e2e seccomp profile, as the gate's validators host ran it
    sh(["docker", "run", "-d", "--name", CHAIN, "--init",
        "--security-opt", f"seccomp={out / 'e2e' / 'seccomp.json'}", "--security-opt", "no-new-privileges",
        "-v", f"{out / 'e2e' / 'bin'}:/e2e/bin:ro", "-v", f"{IMPL}:/latagg:ro", "-v", f"{VOLUME}:{RUN}",
        "dyt-tower-e2e-build", "bash", "-c", f"mkdir -p {RUN}/devnet && exec python3 -I "
        "/latagg/integrations/dytallix/harness/devnet.py \"$@\"", "devnet",
        "--bin", "/e2e/bin", "--work", f"{RUN}/devnet/work", "--epoch-length", str(a.epoch_length),  # makes work/
        "--archive", "--status-s", "5"])
    # the committee: shares the chain's network, so each member reads its own node on 127.0.0.1
    sh(["docker", "run", "-d", "--name", NAME, "--init", "--shm-size", "2g", "--network", f"container:{CHAIN}",
        "-v", f"{IMPL}:/latagg:ro", "-v", f"{VOLUME}:{RUN}", "dyt-tower-certifier", "sleep", "infinity"])
    for _ in range(240):
        if vread("devnet/work/devnet.json").strip():
            break
        time.sleep(5)
    else:
        raise SystemExit(f"devnet.json did not appear in 20 min; see docker logs {CHAIN}")

    block_seconds = a.block_seconds
    if a.window_deadline and block_seconds is None:  # measure: 60 s of the devnet's own heights
        time.sleep(60)
        rows = status_rows(out)
        block_seconds = round((rows[-1]["time"] - rows[0]["time"]) / max(1, height(rows[-1]) - height(rows[0])), 3)
        print(f"measured block time {block_seconds} s", flush=True)

    run = {"started": time.time(), "implementation_commit": head, "implementation_dirty": bool(dirty),
           "dytallix_commit": a.dytallix_commit, "host": "one machine, Docker, no WAN",
           **{k: v for k, v in vars(a).items() if k not in ("out", "no_build")}, "block_seconds": block_seconds}
    (out / "run.json").write_text(json.dumps(run, indent=1))

    first = 1  # the members take over at tower epoch 1 (seats read at height 1: fixed validator set)
    extra = [f"--attempt-blocks {a.attempt_blocks}", f"--attempt-start-slack {a.attempt_start_slack}",
             f"--max-attempts {a.max_attempts}", f"--parallel {a.parallel}"]
    if a.kappa_max is not None:
        extra.append(f"--kappa-max {a.kappa_max}")
    if a.window_deadline:
        extra.append(f"--window-deadline --block-seconds {block_seconds}")
    dexec(f"cd /latagg && LATAGG_SRC=/latagg CARGO_TARGET_DIR=/opt/latagg/lattice-aggregation/target "
          f"python3 -B integrations/dytallix/harness/certifier.py --devnet {RUN}/devnet/work/devnet.json "
          f"--work {RUN} --seats {a.seats} --seats-epoch {first} --seats-height 1 "
          f"--phase-timeout {a.phase_timeout} {' '.join(extra)} > {RUN}/certifier.log 2>&1", detach=True)

    faults, stop = [], threading.Event()
    if a.late or a.offline:
        threading.Thread(target=fault_driver, args=(a, out, a.epoch_length, first + 1, stop, faults),
                         daemon=True).start()
    target, deadline = first + a.epochs, time.time() + a.hours * 3600
    try:
        while time.time() < deadline:
            rows = status_rows(out)
            last = (rows[-1].get("tower") or {}).get("last_certified_epoch") if rows else None
            if last is not None and last >= target:
                break
            time.sleep(30)
    finally:
        stop.set()
        run.update(finished=time.time(), faults=faults)
        (out / "run.json").write_text(json.dumps(run, indent=1))
        sh(f"docker logs {CHAIN} > {shlex.quote(str(out / 'devnet-docker.log'))} 2>&1", check=False)
        sh(f"docker logs {NAME} > {shlex.quote(str(out / 'committee-docker.log'))} 2>&1", check=False)
        (out / "run").mkdir(exist_ok=True)
        sh(["docker", "cp", f"{CHAIN}:{RUN}/.", str(out / "run")], check=False)
        sh(["docker", "rm", "-f", NAME, CHAIN], check=False)
    verdict = sh([sys.executable, "-I", IMPL / "scripts/gate/gate_verdict.py", out / "run/devnet/work/devnet-status.jsonl",
                  "--epoch", str(a.epoch_length), "--need", str(a.epochs), "--json"], check=False, capture=True)
    (out / "verdict.json").write_text(verdict.stdout or verdict.stderr)
    print(verdict.stdout or verdict.stderr)


if __name__ == "__main__":
    main()
