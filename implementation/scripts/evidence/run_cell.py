#!/usr/bin/env python3
"""Run cells of the evidence matrix: one command per cell (standard library only).

  run_cell.py --mpspdz DIR --out DIR --n 63 --tier correctness
  run_cell.py --mpspdz DIR --out DIR --n 63,95,127,191,255 --tier all [--skip-passed]
  run_cell.py --plan [--n ...] [--tier ...]       print the matrix and each cell's commands

A cell is one size n and one tier (docs/evidence/METHODOLOGY.md):

  correctness  audit-mode signing (fixed seed, rnd and message): semi-honest and
               malicious-with-abort, arithmetic and binary SHAKE256; every signature must
               be byte-identical to FIPS 204
  scale        one random-mode signature per protocol and SHAKE256 mode: per-attempt cost
               and FIPS 204 attempts, under the protocol's own randomness
  adversarial  the attack catalogue (scripts/desktop/adversarial.py) at this n
  churn        custody tree -> validator replacement -> stale-share handover (must be
               rejected) -> honest handover -> committee signs, per epoch, with fixed seeds;
               plus the structural churn demo on the 10,125-validator tree

Each cell writes OUT/n<N>-<tier>/: cell.json (what ran), the runs' outputs, build.json,
verification.jsonl (RustCrypto and OpenSSL ML-DSA-65), SHA256SUMS, verdict.json
(scripts/evidence/verdict.py), and OUT/n<N>-<tier>-<commit>.tar.gz.

The repository must be clean: a cell records the commit it ran at and verdict.py fails a
cell whose build is not that commit. --allow-dirty runs anyway (the verdict will fail).
"""
import argparse
import datetime
import json
import os
import pathlib
import platform
import shlex
import socket
import subprocess
import sys
import tarfile

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))
import matrix as M  # noqa: E402
import verdict as V  # noqa: E402

sys.path.insert(0, str(REPO / "scripts" / "desktop"))
import collect_evidence as CE  # noqa: E402

SWEEP = REPO / "scripts" / "desktop" / "sweep.py"
ADVERSARIAL = REPO / "scripts" / "desktop" / "adversarial.py"
COLLECT = REPO / "scripts" / "desktop" / "collect_evidence.py"
CUSTODY = REPO / "scripts" / "committee_signing" / "custody_churn_run.py"
CHURN_DEMO = REPO / "target" / "debug" / "custody_churn_demo"
REFERENCE_CLI = REPO / "target" / "debug" / "committee_signing_reference"


def git(*args):
    r = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True)
    return r.stdout.strip()


def repo_state():
    return git("rev-parse", "HEAD"), bool(git("status", "--porcelain", "--untracked-files=no"))


def machines(n, tier):
    if tier in ("correctness", "scale"):
        return sorted({p for _, ps in M.sweep_runs(n, tier) for p in ps})
    if tier == "adversarial":
        return [M.MALICIOUS, "malicious-atlas-party-test.x", M.BINCHK_TEST]
    return [M.MALICIOUS]


def commands(n, tier, cell, mp, force):
    """[(label, argv, log path or None)] for one cell."""
    py = sys.executable
    out = []
    if tier in ("correctness", "scale"):
        for theta, protocols in M.sweep_runs(n, tier):
            argv = [py, str(SWEEP), "--mpspdz", mp, "--out", str(cell), "--parties", str(n),
                    "--protocols", ",".join(protocols), "--theta", theta, "--resume"]
            if tier == "scale":
                argv.append("--random-only")
            if force:
                argv.append("--force")
            out.append((f"sweep {theta}", argv, cell / "logs" / f"sweep-{theta}.log"))
    elif tier == "adversarial":
        out.append(("adversarial catalogue",
                    [py, str(ADVERSARIAL), "--mpspdz", mp, "--out", str(cell), "--parties", str(n),
                     "--protocol", M.MALICIOUS, "--binary-machine", M.BINCHK_TEST],
                    cell / "logs" / "adversarial.log"))
    elif tier == "churn":
        key_seed, churn_seed = M.churn_seeds(n)
        out.append(("custody -> churn -> handover -> committee",
                    [py, str(CUSTODY), "--mpspdz", mp, "--parties", str(n), "--protocol", M.MALICIOUS,
                     "--shape", M.CUSTODY_SHAPE, "--epochs", str(M.CHURN_EPOCHS),
                     "--per-epoch", str(M.CHURN_PER_EPOCH), "--seed", key_seed, "--churn-seed", churn_seed,
                     "--reuse-compiled", "--report", str(cell / "extra" / "custody-churn.json")],
                    cell / "logs" / "custody-churn.log"))
        out.append(("churn demo (10,125 validators, structural)",
                    [str(CHURN_DEMO), "--out", str(cell / "churn.json")], cell / "churn.txt"))
    return out


def host_info():
    return {"hostname": socket.gethostname().split(".")[0], "system": platform.platform(),
            "machine": platform.machine(), "cores": os.cpu_count(), "python": platform.python_version()}


def run_logged(argv, log):
    log.parent.mkdir(parents=True, exist_ok=True)
    started = datetime.datetime.now().isoformat(timespec="seconds")
    with open(log, "w") as f:
        code = subprocess.run(argv, cwd=str(REPO), stdout=f, stderr=subprocess.STDOUT,
                              stdin=subprocess.DEVNULL).returncode
    return {"started_at": started, "finished_at": datetime.datetime.now().isoformat(timespec="seconds"),
            "exit_code": code}


def short(argv):
    return " ".join(shlex.quote(a) for a in argv).replace(str(REPO) + "/", "").replace(str(pathlib.Path.home()), "~")


def run_cell(n, tier, args, commit, dirty):
    out = pathlib.Path(args.out).resolve()
    cell = out / M.cell_name(n, tier)
    previous = V.load_json(cell / "cell.json")
    if previous and previous.get("commit") != commit:
        print(f"{cell.name}: ran at {previous.get('commit', '?')[:12]}, the repository is at {commit[:12]}; "
              f"move {cell} aside to rerun it at this commit")
        return "INCOMPLETE"
    if args.skip_passed and (V.load_json(cell / "verdict.json") or {}).get("verdict") == "PASS":
        print(f"{cell.name}: PASS already, skipped")
        return "PASS"
    cell.mkdir(parents=True, exist_ok=True)
    (cell / "extra").mkdir(exist_ok=True)
    mp = str(pathlib.Path(args.mpspdz).resolve())
    cmds = commands(n, tier, cell, mp, args.force)
    meta = {"n": n, "t": (n - 1) // 2, "tier": tier, "in_matrix": n in M.SIZES, "commit": commit,
            "dirty": dirty, "machines": machines(n, tier), "host": host_info(),
            "started_at": datetime.datetime.now().isoformat(timespec="seconds"),
            "label": "internal, unreviewed; one host, loopback network",
            "commands": [{"label": label, "command": short(argv)} for label, argv, _ in cmds]}
    if tier == "churn":
        meta["key_seed"], meta["churn_seed"] = M.churn_seeds(n)
    (cell / "cell.json").write_text(json.dumps(meta, indent=1) + "\n")
    print(f"== {cell.name} at {commit[:12]}{' (DIRTY)' if dirty else ''}", flush=True)
    for (label, argv, log), rec in zip(cmds, meta["commands"]):
        print(f"   {label}: {rec['command']}", flush=True)
        rec.update(run_logged(argv, log))
        print(f"   -> exit {rec['exit_code']} at {rec['finished_at']}", flush=True)
        (cell / "cell.json").write_text(json.dumps(meta, indent=1) + "\n")
    for stray in cell.glob("desktop-results*.tar.gz"):  # sweep.py's own tarball; the cell has its own
        stray.unlink()
    collect = [sys.executable, str(COLLECT), "--results", str(cell), "--repo", str(REPO), "--mpspdz", mp,
               "--no-tarball"]
    if args.openssl:
        collect += ["--openssl", args.openssl]
    meta["collect_evidence"] = {"command": short(collect), **run_logged(collect, cell / "logs" / "collect.log")}
    meta["finished_at"] = datetime.datetime.now().isoformat(timespec="seconds")
    (cell / "cell.json").write_text(json.dumps(meta, indent=1) + "\n")
    # SHA256SUMS last, over the final cell.json and logs (collect_evidence.py's covers its own
    # log while still writing it); verdict.json comes after and is derived from the rest.
    CE.write_sums(cell)
    result = V.decide(cell)
    (cell / "verdict.json").write_text(json.dumps(result, indent=1) + "\n")
    tarball = out / f"{cell.name}-{commit[:12]}.tar.gz"
    with tarfile.open(tarball, "w:gz") as tar:
        tar.add(cell, arcname=cell.name)
    print(f"   {cell.name}: {result['verdict']}"
          + (f"; missing {result['missing']}" if result["missing"] else "")
          + (f"; failed {result['failed']}" if result["failed"] else ""))
    print(f"   package {tarball} sha256 {V.sha256_file(tarball)}", flush=True)
    return result["verdict"]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz", help="MP-SPDZ directory built by scripts/desktop/install.sh --binary")
    ap.add_argument("--out", default="evidence-cells")
    ap.add_argument("--n", default=",".join(map(str, M.SIZES)))
    ap.add_argument("--tier", default="all", help=f"comma-separated, from {', '.join(M.TIERS)}, or all")
    ap.add_argument("--openssl", default=None, help="an openssl with ML-DSA-65 (3.5 or later)")
    ap.add_argument("--force", action="store_true", help="pass --force to sweep.py (memory and limit checks)")
    ap.add_argument("--skip-passed", action="store_true", help="skip cells whose verdict is already PASS")
    ap.add_argument("--allow-dirty", action="store_true")
    ap.add_argument("--plan", action="store_true", help="print the cells and their commands, run nothing")
    args = ap.parse_args(argv)
    sizes = [int(x) for x in args.n.split(",") if x.strip()]
    tiers = M.TIERS if args.tier == "all" else [t.strip() for t in args.tier.split(",")]
    for t in tiers:
        if t not in M.TIERS:
            ap.error(f"unknown tier {t}")
    for n in sizes:
        if n < 3 or n % 2 == 0:
            ap.error(f"n = {n}: the committee is n = 2t + 1 with t >= 1")
    commit, dirty = repo_state()
    if args.plan:
        mp = args.mpspdz or "MPSPDZ"
        for n in sizes:
            for t in tiers:
                cell = pathlib.Path(args.out) / M.cell_name(n, t)
                print(f"{M.cell_name(n, t)}{'' if n in M.SIZES else ' (outside the matrix)'}:")
                for label, argv, _ in commands(n, t, cell, mp, args.force):
                    print(f"  {label}: {short(argv)}")
        return 0
    if not args.mpspdz:
        ap.error("--mpspdz is required")
    if dirty and not args.allow_dirty:
        ap.error("the repository has uncommitted changes; commit them first (or --allow-dirty)")
    for path in (REFERENCE_CLI, CHURN_DEMO):
        if not path.exists():
            ap.error(f"missing {path}; run: cargo build --features raw-real-mldsa "
                     f"--bin committee_signing_reference --bin custody_churn_demo")
    verdicts = {}
    for n in sizes:
        for t in tiers:
            verdicts[M.cell_name(n, t)] = run_cell(n, t, args, commit, dirty)
    print("\n".join(f"{k}: {v}" for k, v in verdicts.items()))
    return 0 if all(v == "PASS" for v in verdicts.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
