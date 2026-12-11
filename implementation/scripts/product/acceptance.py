#!/usr/bin/env python3
"""Product acceptance run: every feature in docs/product/FEATURES.md, checked by its tests.

Usage:
  scripts/product/acceptance.py [--out DIR] [--mpspdz DIR] [--parties N] [--quick]
                                [--only IDS] [--members-seats S] [--port-base PORT]

Tier 0 (always; needs Rust and Python 3 with numpy):
  T0.build      cargo build of all binaries (all features)
  T0.rust       cargo test --all-features: every Rust test, 0 failures
  T0.lint       cargo fmt --check and clippy -D warnings
  T0.scripts    Python script tests; a skip of a must-run test is a failure
  T0.artifacts  every committed signature artifact re-verified from its bytes with RustCrypto,
                and rejected with a tampered message
  T0.cli        latagg-checkpoint end to end: genesis key, two rotations, certificate,
                light-client chain check, and rejection of tampered, wrong-key and malformed input
  T0.demo       demo/run_demo.sh (independent verifier crate)

Tier 1 (with --mpspdz, a built MP-SPDZ with atlas-party.x, malicious-atlas-party.x and
malicious-atlas-party-test.x; see mpc/mp-spdz-malicious-atlas/README.md):
  T1.audit          semi-honest committee signs a checkpoint in audit mode; the signature is
                    byte-identical to FIPS 204 and the certificate verifies
  T1.dealerless     malicious-with-abort committee generates its own key (no dealer) and
                    certifies a checkpoint
  T1.rotation       a dealerless genesis committee signs a rotation to a second dealerless
                    committee, which certifies a checkpoint; the light client follows the chain
  T1.handover       checked handover: honest accepted, corrupt (offset) rejected
  T1.injection      malicious deviations abort before the protected openings
  T1.continuous     two epoch services run side by side: epoch 0 certifies several checkpoints and
                    then rotates to epoch 1's key; epoch 1 certifies several checkpoints and refuses
                    a stale height and a request without 2/3 of validator votes; every request
                    carries validator votes that each member checks; the light client verifies
                    the whole log in order
  T1.equivocation   one member derives a different message; the MPC aborts before c~ is opened
  T1.members        separated members (member.py), seats 3/2/2 from validator power (n = 7): each
                    compiles, checks finality and writes its own inputs; the coordinator only
                    schedules. A checkpoint and the rotation are signed, a request with 4 of 7
                    votes is refused by the members, the log verifies, every member scrubs
  T1.members-equivocation
                    a separated member's own setting makes it derive a different message; the
                    MPC aborts before c~ is opened, on every try; the request is recorded as
                    failed and the service keeps serving
  T1.members-abort  a transient abort is retried and signed, a persistent one fails its request,
                    and the epoch goes on to further checkpoints and the rotation
  T1.members-v2     separated members issue version-2 certificates (vote roots): a version-2
                    client verifies the log and a version-1 client refuses it, a request at
                    exactly 2/3 (or below) is refused, validator openings verify, every member
                    scrubs. n = 5 by default; --members-seats S runs it at S seats

Tier 2 (with --cometbft-bin, a directory holding cometbft v0.38.x and qc-cometbft; see
integrations/cometbft/README.md):
  T2.cometbft       a 4-validator CometBFT localnet (kvstore). Two epoch committees certify its
                    finalized blocks; each member checks the commit through its own validator
                    node; a forged block hash and an unauthorized rotation are refused; the
                    rotation is authorized by a finalized transaction; the light client verifies
                    the log and every certified block hash matches the chain

Writes DIR/report.json, DIR/report.md and DIR/logs/. Exit status 0 iff every check that ran
passed. Nothing is skipped silently: a check that cannot run is reported as NOT RUN.
"""
import argparse
import hashlib
import datetime
import json
import os
import pathlib
import platform
import re
import secrets
import signal
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parents[2]
TARGET = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", REPO / "target"))
REF = TARGET / "debug" / "committee_signing_reference"
CLI = TARGET / "debug" / "latagg-checkpoint"
ORCH = REPO / "scripts" / "committee_signing" / "run_committee_signing.py"
INJECT = REPO / "scripts" / "committee_signing" / "malicious_injection.py"
MEMBERS_DEV = REPO / "scripts" / "committee_signing" / "members_dev.py"

# Script tests that must run in an acceptance run (they skip when a prerequisite is missing).
MUST_RUN = ("test_matches_rust_byte_for_byte", "DecomposeFormulaTest", "DytallixFinalityTest")

# Feature ids (docs/product/FEATURES.md) proven by each check.
FEATURES = {
    "T0.build": ["LA-03"],
    "T0.rust": ["LA-01", "LA-02", "LA-04", "LA-10", "LA-11"],
    "T0.lint": [],
    "T0.scripts": ["LA-05", "LA-06", "LA-07", "LA-08"],
    "T0.artifacts": ["LA-05", "LA-06", "LA-07", "LA-08", "LA-12"],
    "T0.cli": ["LA-01", "LA-02", "LA-03"],
    "T0.demo": ["LA-12"],
    "T1.audit": ["LA-05", "LA-09"],
    "T1.dealerless": ["LA-06", "LA-07", "LA-09"],
    "T1.rotation": ["LA-02", "LA-07", "LA-09"],
    "T1.handover": ["LA-08"],
    "T1.injection": ["LA-06"],
    "T1.continuous": ["LA-02", "LA-07", "LA-09", "LA-14", "LA-15"],
    "T1.equivocation": ["LA-15"],
    "T1.members": ["LA-06", "LA-07", "LA-15", "LA-17"],
    "T1.members-equivocation": ["LA-15", "LA-17", "LA-18"],
    "T1.members-abort": ["LA-14", "LA-17", "LA-18"],
    "T1.members-v2": ["LA-17"],
    "T2.cometbft": ["LA-14", "LA-15", "LA-16"],
}


class Run:
    def __init__(self, out):
        self.out = out
        self.logs = out / "logs"
        self.logs.mkdir(parents=True, exist_ok=True)
        self.checks = []

    def sh(self, name, cmd, timeout=None, env=None, cwd=REPO):
        log = self.logs / f"{name}.log"
        start = time.time()
        with log.open("a") as f:
            f.write(f"$ {' '.join(map(str, cmd))}\n")
            f.flush()
            p = subprocess.run([str(c) for c in cmd], cwd=cwd, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, timeout=timeout,
                               env={**os.environ, **(env or {})})
            f.write(p.stdout)
            f.write(f"\n[exit {p.returncode}, {time.time() - start:.1f}s]\n")
        return p

    def record(self, check_id, status, detail, seconds):
        self.checks.append({"id": check_id, "status": status, "detail": detail,
                            "features": FEATURES.get(check_id, []),
                            "seconds": round(seconds, 1), "log": f"logs/{check_id}.log"})
        print(f"[{status:7}] {check_id:16} {detail}", flush=True)

    def check(self, check_id, fn):
        start = time.time()
        try:
            ok, detail = fn(check_id)
            status = "PASS" if ok else "FAIL"
        except Exception as e:  # a crashed check is a failure, with the reason recorded
            status, detail = "FAIL", f"{type(e).__name__}: {e}"
        self.record(check_id, status, detail, time.time() - start)


# ---------------------------------------------------------------- tier 0

def t0_build(run, cid):
    p = run.sh(cid, ["cargo", "build", "--all-features", "--bins"])
    ok = p.returncode == 0 and REF.exists() and CLI.exists()
    return ok, "binaries built" if ok else "build failed"


def t0_rust(run, cid):
    p = run.sh(cid, ["cargo", "test", "--all-features"])
    results = re.findall(r"test result: (\w+)\. (\d+) passed; (\d+) failed; (\d+) ignored", p.stdout)
    passed = sum(int(r[1]) for r in results)
    failed = sum(int(r[2]) for r in results)
    ignored = sum(int(r[3]) for r in results)
    ok = p.returncode == 0 and failed == 0 and passed > 0
    return ok, f"{passed} passed, {failed} failed, {ignored} ignored, {len(results)} test binaries"


def t0_lint(run, cid):
    fmt = run.sh(cid, ["cargo", "fmt", "--all", "--", "--check"])
    clippy = run.sh(cid, ["cargo", "clippy", "--all-targets", "--all-features", "--", "-D",
                          "warnings"])
    ok = fmt.returncode == 0 and clippy.returncode == 0
    return ok, f"fmt {'clean' if fmt.returncode == 0 else 'DIRTY'}, clippy " + (
        "clean" if clippy.returncode == 0 else "WARNINGS")


SCRIPT_RUNNER = r"""
import json, sys, unittest
suite = unittest.defaultTestLoader.discover(sys.argv[1], pattern="test_*.py")
result = unittest.TextTestRunner(verbosity=1, stream=sys.stderr).run(suite)
print(json.dumps({"run": result.testsRun,
                  "failures": [str(t) for t, _ in result.failures + result.errors],
                  "skipped": [[str(t), why] for t, why in result.skipped]}))
"""


def t0_scripts(run, cid):
    p = run.sh(cid, [sys.executable, "-c", SCRIPT_RUNNER, REPO / "script_tests"])
    summary = json.loads(p.stdout.strip().splitlines()[-1])
    bad_skips = [s for s in summary["skipped"] if any(m in s[0] for m in MUST_RUN)]
    ok = not summary["failures"] and not bad_skips and summary["run"] > 0
    detail = (f"{summary['run']} run, {len(summary['failures'])} failed, "
              f"{len(summary['skipped'])} skipped")
    if bad_skips:
        detail += f"; must-run tests skipped: {[s[0] for s in bad_skips]}"
    return ok, detail


def signature_artifacts():
    for p in sorted((REPO / "artifacts" / "committee-signing-prototype").rglob("*.json")):
        d = json.loads(p.read_text())
        if isinstance(d, dict) and isinstance(d.get("signature"), str) and d.get("public_key"):
            yield p, d["public_key"], d["message"].encode(), d["signature"]
    for p in sorted((REPO / "artifacts" / "real-small-distributed-aggregation").glob(
            "*/manifest.json")):
        d = json.loads(p.read_text())
        sig = (d.get("sign") or {}).get("signature_hex")
        if sig:
            yield p, d["params"]["public_key_hex"], d["params"]["message"].encode(), sig


def t0_artifacts(run, cid):
    good, bad, total = 0, [], 0
    for path, pk, msg, sig in signature_artifacts():
        total += 1
        accept = run.sh(cid, [REF, "verify", "--public-key", pk, "--message", msg.hex(),
                              "--signature", sig]).returncode == 0
        tampered = run.sh(cid, [REF, "verify", "--public-key", pk, "--message",
                                (msg + b"!").hex(), "--signature", sig]).returncode == 0
        if accept and not tampered:
            good += 1
        else:
            bad.append(str(path.relative_to(REPO)))
    ok = total > 0 and not bad
    return ok, f"{good}/{total} signatures re-verified from bytes" + (f"; FAILED: {bad}" if bad
                                                                       else "")


def t0_cli(run, cid):
    def cli(*args, expect=0):
        p = run.sh(cid, [CLI, *args])
        if p.returncode != expect:
            raise AssertionError(f"{args[0]} exited {p.returncode}, expected {expect}")
        return p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""

    chain = "acceptance-chain"
    seeds = ["%02x" % (0x40 + e) * 32 for e in range(3)]
    keys = [cli("dev-keygen", "--seed", s) for s in seeds]
    rotations = []
    for e in range(2):
        vset = "%02x" % (0x70 + e) * 32
        args = ["--chain-id", chain, "--from-epoch", str(e), "--old-public-key", keys[e],
                "--new-public-key", keys[e + 1], "--new-validator-set-hash", vset]
        msg = cli("rotation-message", *args)
        sig = cli("dev-sign", "--seed", seeds[e], "--message", msg)
        rotations.append(cli("assemble-rotation", *args, "--signature", sig))
    cp = ["--chain-id", chain, "--epoch", "2", "--height", "4096", "--block-hash", "ab" * 32,
          "--validator-set-hash", "cd" * 32, "--public-key", keys[2]]
    msg = cli("message", *cp)
    sig = cli("dev-sign", "--seed", seeds[2], "--message", msg)
    cert = cli("assemble", *cp, "--signature", sig)
    out = json.loads(cli("verify", "--certificate", cert, "--public-key", keys[2]))
    assert out["valid"] and out["height"] == 4096
    chain_args = ["verify-chain", "--chain-id", chain, "--genesis-epoch", "0", "--genesis-key",
                  keys[0], "--rotation", rotations[0], "--rotation", rotations[1]]
    assert json.loads(cli(*chain_args, "--certificate", cert))["valid"]
    # rejections
    tampered = cert[:-2] + ("00" if cert[-2:] != "00" else "01")
    cli("verify", "--certificate", tampered, "--public-key", keys[2], expect=1)
    cli("verify", "--certificate", cert, "--public-key", keys[1], expect=1)
    cli("verify-chain", "--chain-id", chain, "--genesis-epoch", "0", "--genesis-key", keys[1],
        "--rotation", rotations[0], "--rotation", rotations[1], "--certificate", cert, expect=1)
    cli("verify-chain", "--chain-id", chain, "--genesis-epoch", "0", "--genesis-key", keys[0],
        "--rotation", rotations[1], expect=1)  # skipped epoch
    cli("verify", "--certificate", cert + "00", "--public-key", keys[2], expect=2)  # trailing
    cli("assemble", *cp, "--signature", "00" * 3309, expect=1)  # refuses a bad signature
    return True, ("3-epoch rotation chain and certificate accepted; tampered, wrong-key, "
                  "wrong-genesis, skipped-epoch, malformed and unsigned inputs rejected")


def t0_demo(run, cid):
    p = run.sh(cid, [REPO / "demo" / "run_demo.sh"])
    ok = p.returncode == 0 and "PASS" in p.stdout
    return ok, "independent verifier accepts the committed signature" if ok else "demo failed"


# ---------------------------------------------------------------- tier 1

class Mpc:
    def __init__(self, run, mpspdz, parties, port_base=None, members_seats=None):
        self.run, self.mpspdz, self.parties = run, mpspdz, parties
        self.members_seats = members_seats
        # Linux hands out ephemeral ports from 32768: a desktop run passes a base below it
        self.port = port_base if port_base is not None else 30000 + secrets.randbelow(200) * 100

    def next_port(self):
        self.port += self.parties + 16  # avoid TIME_WAIT collisions between runs
        return self.port

    def sign(self, cid, protocol, extra, report_name):
        report = self.run.out / f"{report_name}.json"
        p = self.run.sh(cid, [sys.executable, ORCH, "--mpspdz", self.mpspdz, "--parties",
                              self.parties, "--protocol", protocol, "--port", self.next_port(),
                              "--report", report, *extra])
        data = json.loads(report.read_text()) if report.exists() else {}
        return p.returncode, data


def write_json(path, obj):
    path.write_text(json.dumps(obj))
    return path


def checkpoint_file(run, name, chain, epoch, height):
    return write_json(run.out / f"{name}.checkpoint.json", {
        "chain_id": chain, "epoch": epoch, "height": height,
        "block_hash": secrets.token_hex(32), "validator_set_hash": secrets.token_hex(32)})


def t1_audit(mpc, cid):
    cp = checkpoint_file(mpc.run, "audit", "acceptance-chain", 0, 100)
    code, r = mpc.sign(cid, "atlas-party.x", ["--mode", "audit", "--seed", "11" * 32, "--rnd",
                                              "03" * 32, "--checkpoint", cp,
                                              "--certificate-out", mpc.run.out / "audit.cert"],
                       "audit")
    ok = code == 0 and r.get("signature_matches_reference") and r.get("certificate_verify")
    return ok, (f"n={mpc.parties} semi-honest, {len(r.get('attempts', []))} attempts, "
                f"byte-identical={r.get('signature_matches_reference')}, "
                f"certificate verified={r.get('certificate_verify')}")


def t1_dealerless(mpc, cid):
    cp = checkpoint_file(mpc.run, "dealerless", "acceptance-chain", 0, 200)
    code, r = mpc.sign(cid, "malicious-atlas-party.x", ["--dealerless", "--checkpoint", cp,
                                                        "--certificate-out",
                                                        mpc.run.out / "dealerless.cert"],
                       "dealerless")
    ok = (code == 0 and r.get("keygen", {}).get("key_setup") == "dealerless"
          and r.get("rustcrypto_verify") and r.get("certificate_verify"))
    return ok, (f"n={mpc.parties} malicious-with-abort, dealerless key, "
                f"{len(r.get('attempts', []))} attempts, certificate verified="
                f"{r.get('certificate_verify')}")


def t1_rotation(mpc, cid):
    run, chain = mpc.run, "acceptance-chain"
    # Epoch 1 committee: generates its own key and certifies a checkpoint.
    cp = checkpoint_file(run, "epoch1", chain, 1, 300)
    code1, r1 = mpc.sign(cid, "malicious-atlas-party.x",
                         ["--dealerless", "--checkpoint", cp, "--certificate-out",
                          run.out / "epoch1.cert"], "epoch1")
    if code1 != 0 or not r1.get("certificate_verify"):
        return False, "epoch-1 committee did not certify its checkpoint"
    # Genesis committee: generates its own key and signs the rotation to epoch 1's key.
    rot = write_json(run.out / "rotation.json", {
        "chain_id": chain, "from_epoch": 0, "new_validator_set_hash": secrets.token_hex(32),
        "new_public_key": r1["public_key"]})
    code0, r0 = mpc.sign(cid, "malicious-atlas-party.x",
                         ["--dealerless", "--rotation", rot, "--certificate-out",
                          run.out / "rotation.bin"], "genesis")
    if code0 != 0 or not r0.get("certificate_verify"):
        return False, "genesis committee did not sign the rotation"
    p = run.sh(cid, [CLI, "verify-chain", "--chain-id", chain, "--genesis-epoch", "0",
                     "--genesis-key", r0["public_key"], "--rotation", r0["certificate"],
                     "--certificate", r1["certificate"]])
    ok = p.returncode == 0 and json.loads(p.stdout.strip().splitlines()[-1])["valid"]
    return ok, ("light client: genesis committee key -> rotation -> epoch-1 committee "
                f"certificate, valid={ok} (two independent dealerless committees)")


def t1_handover(mpc, cid):
    code_h, r_h = mpc.sign(cid, "malicious-atlas-party.x",
                           ["--mode", "audit", "--seed", "11" * 32, "--rnd", "03" * 32,
                            "--handover", "honest"], "handover-honest")
    code_o, r_o = mpc.sign(cid, "malicious-atlas-party.x",
                           ["--handover", "offset"], "handover-offset")
    honest = code_h == 0 and r_h.get("handover", {}).get("accepted") and r_h.get(
        "signature_matches_reference")
    rejected = code_o == 0 and r_o.get("handover", {}).get("accepted") is False
    return honest and rejected, (f"honest handover accepted and signed={bool(honest)}, "
                                 f"corrupt (offset) handover rejected={bool(rejected)}")


def t1_injection(mpc, cid):
    report = mpc.run.out / "injection.json"
    scenarios = ["validity", "keccak", "phase-b", "opening", "keygen", "handover"]
    p = mpc.run.sh(cid, [sys.executable, INJECT, "--mpspdz", mpc.mpspdz, "--parties",
                         mpc.parties, "--port", mpc.next_port(), "--report", report, *scenarios])
    return p.returncode == 0, f"{len(scenarios)} deviation scenarios abort before protected openings"


def clone_mpspdz(src, suffix):
    """A second MP-SPDZ directory, so two committees can run at once (their persistence
    and input files would otherwise collide). APFS clones it without copying data."""
    dest = src.parent / f"{src.name}-{suffix}"
    if not dest.exists():
        if subprocess.run(["cp", "-cR", str(src), str(dest)]).returncode != 0:
            subprocess.run(["cp", "-R", str(src), str(dest)], check=True)
    return dest


def stop_group(proc, grace=30):
    """End a service started in its own session, with every member and party under it."""
    if proc.poll() is not None:
        return
    for sig, wait in ((signal.SIGTERM, grace), (signal.SIGKILL, 10)):
        try:
            os.killpg(proc.pid, sig)
        except ProcessLookupError:
            return
        try:
            proc.wait(timeout=wait)
            return
        except subprocess.TimeoutExpired:
            pass


def wait_for(path, proc, timeout):
    start = time.time()
    while not path.exists():
        if proc.poll() is not None:
            raise RuntimeError(f"service exited with {proc.returncode} before writing {path.name}")
        if time.time() - start > timeout:
            raise TimeoutError(f"no {path} after {timeout} s")
        time.sleep(1)
    return path.read_text().strip()


def submit(svc, name, request):
    inbox = svc / "inbox"
    inbox.mkdir(parents=True, exist_ok=True)
    tmp = inbox / f".{name}.tmp"
    tmp.write_text(json.dumps(request))
    os.replace(tmp, inbox / f"{name}.json")


class Validators:
    """Plays one epoch's validator set: 4 development keys with equal power."""

    def __init__(self, run, cid, epoch, path):
        self.run, self.cid = run, cid
        self.seeds = ["%02x" % (0xA0 + 4 * epoch + i) * 32 for i in range(4)]
        keys = [self.cli("dev-keygen", "--seed", sd) for sd in self.seeds]
        path.write_text(json.dumps({"validators": [{"public_key": k, "power": 1} for k in keys]}))
        self.path = path
        self.hash = self.cli("validator-set-hash", "--validator-set", str(path))

    def cli(self, *args):
        p = self.run.sh(self.cid, [CLI, *args])
        if p.returncode != 0:
            raise RuntimeError(f"latagg-checkpoint {args[0]} failed")
        return p.stdout.strip().splitlines()[-1]

    def proof(self, message_hex, signers):
        return {"votes": [{"index": i, "signature": self.cli("dev-sign", "--seed", self.seeds[i],
                                                               "--message", message_hex)}
                          for i in signers]}


def t1_continuous(mpc, cid):
    run, chain = mpc.run, "acceptance-chain"
    svc = [run.out / "epoch-service-0", run.out / "epoch-service-1"]
    dirs = [mpc.mpspdz, clone_mpspdz(mpc.mpspdz, "epoch1")]
    vsets = [Validators(run, cid, e, run.out / f"validator-set-{e}.json") for e in (0, 1)]
    log = run.logs / f"{cid}.log"

    def start(e):
        return subprocess.Popen(
            [sys.executable, ORCH, "--mpspdz", dirs[e], "--parties", str(mpc.parties),
             "--protocol", "malicious-atlas-party.x", "--dealerless", "--service-dir", svc[e],
             "--chain-id", chain, "--epoch", str(e), "--validator-set", vsets[e].path,
             "--port", str(mpc.next_port() + 5000 * e), "--service-idle-timeout", "1800",
             "--report", run.out / f"epoch-service-{e}.json"],
            cwd=REPO, stdout=log.open("a"), stderr=subprocess.STDOUT)

    def checkpoint_request(e, pk, height, signers=(0, 1, 2)):
        block = secrets.token_hex(32)
        msg = vsets[e].cli("message", "--chain-id", chain, "--epoch", str(e), "--height",
                           str(height), "--block-hash", block, "--validator-set-hash",
                           vsets[e].hash, "--public-key", pk)
        return {"type": "checkpoint", "height": height, "block_hash": block,
                "finality_proof": vsets[e].proof(msg, signers)}

    # Epoch 1's committee must exist first: epoch 0's last act is to rotate to its key.
    p1 = start(1)
    pk1 = wait_for(svc[1] / "public_key.hex", p1, 1800)
    p0 = start(0)
    pk0 = wait_for(svc[0] / "public_key.hex", p0, 1800)
    for i, h in enumerate((100, 200)):
        submit(svc[0], f"{i:03d}-checkpoint", checkpoint_request(0, pk0, h))
    rot_msg = vsets[0].cli("rotation-message", "--chain-id", chain, "--from-epoch", "0",
                           "--old-public-key", pk0, "--new-public-key", pk1,
                           "--new-validator-set-hash", vsets[1].hash)
    submit(svc[0], "009-rotation", {"type": "rotation", "new_public_key": pk1,
                                    "new_validator_set_hash": vsets[1].hash,
                                    "finality_proof": vsets[0].proof(rot_msg, (0, 1, 2))})
    if p0.wait(timeout=7200) != 0:
        return False, "epoch-0 service failed"
    submit(svc[1], "000-checkpoint", checkpoint_request(1, pk1, 300))
    submit(svc[1], "001-checkpoint", checkpoint_request(1, pk1, 400))
    submit(svc[1], "002-checkpoint", checkpoint_request(1, pk1, 350))  # stale height
    submit(svc[1], "003-checkpoint", checkpoint_request(1, pk1, 500, signers=(0, 1)))  # 2 of 4
    while len(list((svc[1] / "done").glob("*.json"))) < 4:
        if p1.poll() is not None:
            return False, "epoch-1 service exited early"
        time.sleep(1)
    (svc[1] / "stop").write_text("")
    code1 = p1.wait(timeout=600)
    stale = json.loads((svc[1] / "out" / "002-checkpoint.json").read_text())
    unfinal = json.loads((svc[1] / "out" / "003-checkpoint.json").read_text())

    def cert(e, name):
        return (svc[e] / "out" / f"{name}.cert").read_text().strip()

    items = [cert(0, "000-checkpoint"), cert(0, "001-checkpoint"), cert(0, "009-rotation"),
             cert(1, "000-checkpoint"), cert(1, "001-checkpoint")]
    base = [CLI, "verify-log", "--chain-id", chain, "--genesis-epoch", "0", "--genesis-key", pk0]
    good = run.sh(cid, base + [x for it in items for x in ("--item", it)])
    summary = json.loads(good.stdout.strip().splitlines()[-1])
    # Out of order: an epoch-1 certificate before the rotation must be rejected.
    bad_order = [items[0], items[3], items[2]]
    bad = run.sh(cid, base + [x for it in bad_order for x in ("--item", it)])
    stale_refused = stale.get("accepted") is False
    unfinal_refused = unfinal.get("accepted") is False and "refuses" in unfinal.get("error", "")
    ok = (good.returncode == 0 and summary == {**summary, "valid": True, "certificates": 4,
                                                "rotations": 1, "epoch": 1}
          and bad.returncode == 1 and code1 == 0 and stale_refused and unfinal_refused)
    return ok, (f"epoch 0: 2 certificates + rotation; epoch 1: 2 certificates; every request "
                f"carried 3-of-4 validator votes checked by each member; stale height refused="
                f"{stale_refused}; 2-of-4 votes refused={unfinal_refused}; log verified="
                f"{good.returncode == 0} ({summary.get('certificates')} certificates, "
                f"{summary.get('rotations')} rotation); out-of-order log rejected="
                f"{bad.returncode == 1}")


def t1_equivocation(mpc, cid):
    """One member derived a different message: the MPC must abort before c~ is opened."""
    report = mpc.run.out / "equivocation.json"
    p = mpc.run.sh(cid, [sys.executable, ORCH, "--mpspdz", mpc.mpspdz, "--parties",
                         mpc.parties, "--protocol", "malicious-atlas-party.x", "--port",
                         mpc.next_port(), "--message", "equivocation test",
                         "--test-equivocate-member", "1", "--report", report])
    aborted = p.returncode != 0 and "committee members disagree on the message" in p.stdout
    opened = re.search(r"^attempt \d+: accept=", p.stdout, re.M) is not None
    return aborted and not opened, (f"member 1 derived a different message: MPC aborted="
                                    f"{aborted}, any attempt completed={opened}")


def members_service(mpc, cid, name, powers, seats, member_test=None, version=1):
    """Set up separated members (members_dev.py) and start their epoch-0 service."""
    run = mpc.run
    d = run.out / name
    # members derive their ports inside this range and refuse one that reaches the ephemeral
    # range (>= 32768, member.py check_ports): a random base in 20000..27900, 4000 wide
    port = 20000 + secrets.randbelow(80) * 100
    p = run.sh(cid, [sys.executable, MEMBERS_DEV, "setup", d, "--powers", powers, "--seats", seats,
                     "--mpspdz", mpc.mpspdz, "--ports", f"{port}-{port + 4000}",
                     "--certificate-version", str(version)])
    if p.returncode != 0:
        raise RuntimeError("members_dev.py setup failed")
    if member_test:
        index, test = member_test
        cfg = json.loads((d / f"member-{index}.json").read_text())
        (d / f"member-{index}.json").write_text(json.dumps({**cfg, "test": test}))
    weights = [int(w) for w in powers.split(",")]
    parties = sum(w * int(seats) // sum(weights) for w in weights)  # member.floor_seats
    log = run.logs / f"{cid}-service.log"
    # its own session, so a failed check can end the service with every member and party
    proc = subprocess.Popen(
        [sys.executable, ORCH, "--members", d / "members.json", "--parties", str(parties),
         "--service-dir", d / "svc", "--chain-id", "members-dev-chain", "--epoch", "0",
         "--validator-set", d / "validator-set.json", "--port", str(port), "--port-max",
         str(port + 4000), "--service-idle-timeout", str(1800 * slow_factor(parties)),
         "--report", d / "report.json", "--certificate-version", str(version)],
        cwd=REPO, stdout=log.open("w"), stderr=subprocess.STDOUT, start_new_session=True)
    try:
        pk = wait_for(d / "svc" / "public_key.hex", proc, 3600 * slow_factor(parties))
    except BaseException:
        stop_group(proc)
        raise
    return d, proc, pk, log


def slow_factor(parties):
    """Timeout multiplier: the n <= 15 timeouts, three times longer for larger committees."""
    return 1 if parties <= 15 else 3


def members_submit(mpc, cid, d, name, kind, arg, signers, version=1):
    p = mpc.run.sh(cid, [sys.executable, MEMBERS_DEV, "submit", d, d / "svc", name, kind, arg,
                         "--signers", signers, "--certificate-version", str(version)])
    if p.returncode != 0:
        raise RuntimeError(f"members_dev.py submit {name} failed")


def t1_members(mpc, cid):
    """Separated members, uneven seats: each derives its own inputs; the coordinator schedules."""
    d, proc, pk, _ = members_service(mpc, cid, "members", "3,2,2", "7")
    members_submit(mpc, cid, d, "000-checkpoint", "checkpoint", "100", "0,1")   # 5 of 7
    members_submit(mpc, cid, d, "001-checkpoint", "checkpoint", "200", "1,2")   # 4 of 7: refused
    members_submit(mpc, cid, d, "009-rotation", "rotation", "c1" * 32, "0,1,2")
    if proc.wait(timeout=7200) != 0:
        return False, "the members' epoch service failed"
    svc = d / "svc"
    unfinal = json.loads((svc / "out" / "001-checkpoint.json").read_text())
    items = [(svc / "out" / f"{n}.cert").read_text().strip() for n in ("000-checkpoint", "009-rotation")]
    p = mpc.run.sh(cid, [CLI, "verify-log", "--chain-id", "members-dev-chain", "--genesis-epoch", "0",
                         "--genesis-key", pk, *[x for it in items for x in ("--item", it)]])
    summary = json.loads(p.stdout.strip().splitlines()[-1]) if p.returncode == 0 else {}
    leftovers = [f.name for i in range(3) for sub in ("Persistence", "Player-Data")
                 for f in (d / f"member-{i}-state" / "epoch-0" / "mp-spdz" / sub).glob("*")
                 if f.name.endswith((".key", ".data")) or f.name.startswith(("Memory-", "Input-"))]
    states = {json.loads((d / f"member-{i}-state" / "epoch-0" / "state.json").read_text())["stage"]
              for i in range(3)}
    report = json.loads((d / "report.json").read_text())
    refused = unfinal.get("accepted") is False and "member refuses" in unfinal.get("error", "")
    ok = (summary.get("valid") is True and summary.get("certificates") == 1
          and summary.get("rotations") == 1 and refused and not leftovers
          and states == {"scrubbed"} and report["keygen"].get("members") == 3)
    return ok, (f"3 members with their own state and MP-SPDZ work directories, seats 3/2/2 "
                f"(n=7), malicious-with-abort, dealerless key agreed by every member, members' "
                f"compiled programs identical; 4-of-7 votes refused by the members={refused}; "
                f"log verified={summary.get('valid')} ({summary.get('certificates')} certificate, "
                f"{summary.get('rotations')} rotation); every member scrubbed="
                f"{states == {'scrubbed'}}, secret files left={len(leftovers)}; single host, "
                f"peer certificates relayed, not pinned")


def wait_done(svc, names, proc, timeout=3600):
    start = time.time()
    while not all((svc / "out" / f"{n}.json").exists() for n in names):
        if proc.poll() is not None:
            raise RuntimeError(f"service exited with {proc.returncode} before answering {names}")
        if time.time() - start > timeout:
            raise TimeoutError(f"no answer to {names} after {timeout} s")
        time.sleep(1)
    return [json.loads((svc / "out" / f"{n}.json").read_text()) for n in names]


def t1_members_equivocation(mpc, cid):
    """A member's own configuration makes it derive a different message: the MPC aborts on
    every try, the request is recorded as failed, and the service keeps running."""
    d, proc, _, log = members_service(mpc, cid, "members-equivocation", "1,1,1", "3",
                                      member_test=(1, {"equivocate": True}))
    members_submit(mpc, cid, d, "000-checkpoint", "checkpoint", "100", "0,1,2")
    (entry,) = wait_done(d / "svc", ["000-checkpoint"], proc)
    alive = proc.poll() is None
    (d / "svc" / "stop").write_text("")
    code = proc.wait(timeout=600)
    text = log.read_text()
    aborted = (entry.get("accepted") is False and "aborted on all 3 tries" in entry.get("error", "")
               and "committee members disagree on the message" in text)
    opened = re.search(r"^attempt \d+: accept=", text, re.M) is not None
    ok = aborted and not opened and alive and code == 0
    return ok, (f"member 1 (its own test setting) derived a different message: MPC aborted on "
                f"every try={aborted}, any attempt completed={opened}, service still serving "
                f"afterwards={alive}, clean stop={code == 0}")


def t1_members_abort(mpc, cid):
    """Aborts cost liveness, not the epoch: a transient abort is retried and signed, a
    persistent one fails its request, and the service goes on to the rotation."""
    d, proc, pk, log = members_service(mpc, cid, "members-abort", "1,1,1", "3",
                                       member_test=(1, {"abort_phase_a": 1,
                                                        "equivocate_heights": [200]}))
    members_submit(mpc, cid, d, "000-checkpoint", "checkpoint", "100", "0,1,2")  # aborts once
    members_submit(mpc, cid, d, "001-checkpoint", "checkpoint", "200", "0,1,2")  # always aborts
    members_submit(mpc, cid, d, "002-checkpoint", "checkpoint", "300", "0,1,2")
    members_submit(mpc, cid, d, "009-rotation", "rotation", "c1" * 32, "0,1,2")
    code = proc.wait(timeout=7200)
    svc = d / "svc"
    first, failed, third, rot = [json.loads((svc / "out" / f"{n}.json").read_text()) for n in
                                 ("000-checkpoint", "001-checkpoint", "002-checkpoint", "009-rotation")]
    items = [(svc / "out" / f"{n}.cert").read_text().strip()
             for n in ("000-checkpoint", "002-checkpoint", "009-rotation")]
    p = mpc.run.sh(cid, [CLI, "verify-log", "--chain-id", "members-dev-chain", "--genesis-epoch", "0",
                         "--genesis-key", pk, *[x for it in items for x in ("--item", it)]])
    summary = json.loads(p.stdout.strip().splitlines()[-1]) if p.returncode == 0 else {}
    report = json.loads((d / "report.json").read_text())
    retried = first.get("accepted") is True and first.get("tries") == 2
    gave_up = failed.get("accepted") is False and failed.get("tries") == 3
    ok = (code == 0 and retried and gave_up and third.get("accepted") is True
          and rot.get("accepted") is True and summary.get("valid") is True
          and summary.get("certificates") == 2 and report.get("failed_requests") == 1)
    return ok, (f"n=3 separated members: height 100 aborted once and signed on try 2={retried}; "
                f"height 200 aborted on all 3 tries and was recorded as failed={gave_up}; height "
                f"300 and the rotation then signed; log verified={summary.get('valid')} "
                f"({summary.get('certificates')} certificates, {summary.get('rotations')} rotation); "
                f"service exit {code}")


def t1_members_v2(mpc, cid):
    """Version-2 certificates from separated members: each member roots the votes it checked;
    the certificates verify under a client that requires version 2, and every validator's
    vote opens against them.

    By default 4 members with powers 2/1/1/1 hold S = 5 seats. With --members-seats S the
    powers are 3/2/2/2 (S = 63 gives 21/14/14/14): validators 1-3 then hold exactly 2/3 of the
    power, so the refused request sits on the boundary of the more-than-2/3 rule."""
    seats = mpc.members_seats or 5
    powers = "3,2,2,2" if mpc.members_seats else "2,1,1,1"
    weights = [int(w) for w in powers.split(",")]
    split = [w * seats // sum(weights) for w in weights]  # member.floor_seats
    d, proc, pk, _ = members_service(mpc, cid, "members-v2", powers, str(seats), version=2)
    try:
        members_submit(mpc, cid, d, "000-checkpoint", "checkpoint", "100", "0,1,2", version=2)
        members_submit(mpc, cid, d, "001-checkpoint", "checkpoint", "200", "1,2,3", version=2)  # refused
        members_submit(mpc, cid, d, "002-checkpoint", "checkpoint", "300", "0,1,3", version=2)
        members_submit(mpc, cid, d, "009-rotation", "rotation", "c1" * 32, "0,1,2,3")
        code = proc.wait(timeout=7200 * slow_factor(sum(split)))
    finally:
        stop_group(proc)  # only does something if the wait above failed
    if code != 0:
        return False, "the members' epoch service failed"
    svc = d / "svc"
    unfinal = json.loads((svc / "out" / "001-checkpoint.json").read_text())
    refused = unfinal.get("accepted") is False and "more than 2/3" in unfinal.get("error", "")
    items = [(svc / "out" / f"{n}.cert").read_text().strip()
             for n in ("000-checkpoint", "002-checkpoint", "009-rotation")]
    base = [CLI, "verify-log", "--chain-id", "members-dev-chain", "--genesis-epoch", "0",
            "--genesis-key", pk, *[x for it in items for x in ("--item", it)]]
    v2 = mpc.run.sh(cid, base + ["--certificate-version", "2"])
    v1 = mpc.run.sh(cid, base)  # a client that requires version 1 must refuse these
    summary = json.loads(v2.stdout.strip().splitlines()[-1]) if v2.returncode == 0 else {}
    voted = []
    for i in range(4):
        opening = d / f"opening-{i}.json"
        o = mpc.run.sh(cid, [CLI, "open", "--validator-set", d / "validator-set.json",
                             "--finality-proof", svc / "out" / "000-checkpoint.votes.json",
                             "--index", str(i)])
        opening.write_text(o.stdout.strip().splitlines()[-1])
        check = mpc.run.sh(cid, [CLI, "verify-opening", "--certificate", "@" + str(svc / "out" / "000-checkpoint.cert"),
                                 "--public-key", pk, "--validator-set", d / "validator-set.json",
                                 "--opening", opening])
        voted.append(json.loads(check.stdout.strip().splitlines()[-1]).get("voted") if check.returncode == 0 else None)
    retained = all((d / f"member-{i}-state" / "epoch-0" / "votes" / "height-100.json").exists() for i in range(4))
    leftovers = [f.name for i in range(4) for sub in ("Persistence", "Player-Data")
                 for f in (d / f"member-{i}-state" / "epoch-0" / "mp-spdz" / sub).glob("*")
                 if f.name.endswith((".key", ".data")) or f.name.startswith(("Memory-", "Input-"))]
    states = {json.loads((d / f"member-{i}-state" / "epoch-0" / "state.json").read_text())["stage"]
              for i in range(4)}
    report = json.loads((d / "report.json").read_text())
    n = report.get("parties")
    cert_len = len(bytes.fromhex(items[0]))
    ok = (summary.get("valid") is True and summary.get("certificates") == 2 and v1.returncode == 1
          and refused and voted == [True, True, True, False] and retained and n == sum(split)
          and report["keygen"].get("key_setup") == "dealerless" and report["keygen"].get("members") == 4
          and not leftovers and states == {"scrubbed"})
    refused_power = sum(weights[1:])
    return ok, (f"4 separated members, seats {'/'.join(map(str, split))} (n={n}), malicious-with-abort, "
                f"dealerless key agreed by every member={report['keygen'].get('members') == 4}: "
                f"version-2 certificates ({cert_len} bytes) with the members' own vote roots; log "
                f"verified by a version-2 client={summary.get('valid')}, refused by a version-1 "
                f"client={v1.returncode == 1}; {refused_power}-of-{sum(weights)} votes refused="
                f"{refused}; openings of validators 0-3 under the first certificate show voted="
                f"{voted}; every member kept the vote set it checked={retained}; every member "
                f"scrubbed={states == {'scrubbed'}}, secret files left={len(leftovers)}")


def t2_cometbft(mpc, cid, bin_dir):
    run = mpc.run
    localnet = REPO / "integrations" / "cometbft" / "localnet.py"
    net = run.out / "cometbft-localnet"
    up = run.sh(cid, [sys.executable, localnet, "up", "--dir", net, "--cometbft",
                      bin_dir / "cometbft"])
    if up.returncode != 0:
        return False, "localnet did not start"
    state = json.loads((net / "localnet.json").read_text())
    try:
        return t2_cometbft_body(mpc, cid, bin_dir, net, state, localnet)
    finally:
        run.sh(cid, [sys.executable, localnet, "down", "--dir", net])


def t2_cometbft_body(mpc, cid, bin_dir, net, state, localnet):
    from urllib.request import urlopen
    run, chain = mpc.run, state["chain_id"]
    env = {"QC_COMETBFT": str(bin_dir / "qc-cometbft")}

    def node(i, method, **params):
        query = "&".join(f"{k}={v}" for k, v in params.items())
        with urlopen(f"{state['rpc'][i]}/{method}?{query}", timeout=30) as r:
            return json.loads(r.read())["result"]

    def finalized(min_height):
        """A finalized height >= min_height, its block hash and validators_hash (operator's view,
        node 0). Members re-check all of it through their own nodes."""
        while True:
            latest = int(node(0, "status")["sync_info"]["latest_block_height"]) - 1
            if latest >= min_height:
                c = node(0, "commit", height=latest)["signed_header"]
                return latest, c["commit"]["block_id"]["hash"].lower(), \
                    c["header"]["validators_hash"].lower()
            time.sleep(1)

    h0, _, vals_hash = finalized(3)
    svc = [run.out / "cometbft-epoch-0", run.out / "cometbft-epoch-1"]
    dirs = [mpc.mpspdz, clone_mpspdz(mpc.mpspdz, "epoch1")]
    members = ",".join(state["rpc"][1:1 + mpc.parties])  # each member: its own validator node
    log = run.logs / f"{cid}.log"

    def start(e):
        return subprocess.Popen(
            [sys.executable, ORCH, "--mpspdz", dirs[e], "--parties", str(mpc.parties),
             "--protocol", "malicious-atlas-party.x", "--dealerless", "--service-dir", svc[e],
             "--chain-id", chain, "--epoch", str(e), "--finality", "cometbft",
             "--validator-set-hash", vals_hash, "--member-rpc", members,
             "--port", str(mpc.next_port() + 5000 * e), "--service-idle-timeout", "1800",
             "--report", run.out / f"cometbft-epoch-{e}.json"],
            cwd=REPO, stdout=log.open("a"), stderr=subprocess.STDOUT, env={**os.environ, **env})

    p1 = start(1)
    pk1 = wait_for(svc[1] / "public_key.hex", p1, 1800)
    p0 = start(0)
    pk0 = wait_for(svc[0] / "public_key.hex", p0, 1800)
    certified = {}
    last = h0
    for i in range(2):
        h, bh, _ = finalized(last + 2)
        last = h
        certified[(0, f"{i:03d}-checkpoint")] = (h, bh)
        submit(svc[0], f"{i:03d}-checkpoint", {"type": "checkpoint", "height": h, "block_hash": bh})
    h, bh, _ = finalized(last + 2)
    forged = ("0" if bh[0] != "0" else "1") + bh[1:]
    submit(svc[0], "005-forged", {"type": "checkpoint", "height": h, "block_hash": forged})
    rot_msg = run.sh(cid, [CLI, "rotation-message", "--chain-id", chain, "--from-epoch", "0",
                           "--old-public-key", pk0, "--new-public-key", pk1,
                           "--new-validator-set-hash", vals_hash]).stdout.strip().splitlines()[-1]
    unauthorized, _, _ = finalized(h + 1)  # a block without the rotation transaction
    submit(svc[0], "008-rotation-unauthorized", {"type": "rotation", "new_public_key": pk1,
                                                 "new_validator_set_hash": vals_hash,
                                                 "authorization_height": unauthorized})
    tx = "qc-rotation=" + hashlib.sha256(bytes.fromhex(rot_msg)).hexdigest()
    committed = run.sh(cid, [sys.executable, localnet, "tx", "--dir", net, "--tx", tx])
    auth_height = json.loads(committed.stdout.strip().splitlines()[-1])["height"]
    finalized(auth_height + 1)  # its commit exists once the next block is decided
    submit(svc[0], "009-rotation", {"type": "rotation", "new_public_key": pk1,
                                    "new_validator_set_hash": vals_hash,
                                    "authorization_height": auth_height})
    if p0.wait(timeout=7200) != 0:
        return False, "epoch-0 service failed"
    last = auth_height
    for i in range(2):
        h, bh, _ = finalized(last + 2)
        last = h
        certified[(1, f"{i:03d}-checkpoint")] = (h, bh)
        submit(svc[1], f"{i:03d}-checkpoint", {"type": "checkpoint", "height": h, "block_hash": bh})
    while len(list((svc[1] / "done").glob("*.json"))) < 2:
        if p1.poll() is not None:
            return False, "epoch-1 service exited early"
        time.sleep(1)
    (svc[1] / "stop").write_text("")
    code1 = p1.wait(timeout=600)

    def out(e, name):
        return json.loads((svc[e] / "out" / f"{name}.json").read_text())

    def cert(e, name):
        return (svc[e] / "out" / f"{name}.cert").read_text().strip()

    forged_refused = out(0, "005-forged").get("accepted") is False
    unauth_refused = out(0, "008-rotation-unauthorized").get("accepted") is False
    items = [cert(0, "000-checkpoint"), cert(0, "001-checkpoint"), cert(0, "009-rotation"),
             cert(1, "000-checkpoint"), cert(1, "001-checkpoint")]
    good = run.sh(cid, [CLI, "verify-log", "--chain-id", chain, "--genesis-epoch", "0",
                        "--genesis-key", pk0] + [x for it in items for x in ("--item", it)])
    summary = json.loads(good.stdout.strip().splitlines()[-1])
    # Every certified block hash is the chain's block at that height (asked of the last node).
    matches = all(
        bytes.fromhex(cert(e, name))[6 + len(chain) + 16:6 + len(chain) + 48].hex() ==
        node(len(state["rpc"]) - 1, "commit", height=h)["signed_header"]["commit"]["block_id"][
            "hash"].lower()
        for (e, name), (h, _) in certified.items())
    ok = (good.returncode == 0 and summary.get("certificates") == 4 and code1 == 0
          and forged_refused and unauth_refused and matches)
    return ok, (f"CometBFT {state.get('cometbft_version')} localnet, 4 validators, chain "
                f"{chain}: 4 finalized blocks certified across 2 epochs; members checked each "
                f"commit through their own validator nodes; forged block hash refused="
                f"{forged_refused}; rotation without its transaction refused={unauth_refused}; "
                f"log verified={good.returncode == 0}; certified hashes match the chain={matches}")


# ---------------------------------------------------------------- main

def environment(mpspdz):
    def out(cmd, cwd=REPO):
        try:
            return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True).stdout.strip()
        except OSError:
            return None
    env = {"git_commit": out(["git", "rev-parse", "HEAD"]),
           "git_dirty": bool(out(["git", "status", "--porcelain", "--untracked-files=no"])),
           "rustc": out(["rustc", "--version"]), "python": platform.python_version(),
           "host": f"{platform.system()} {platform.machine()}", "cpus": os.cpu_count(),
           "date": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")}
    if mpspdz:
        env["mpspdz_commit"] = out(["git", "rev-parse", "HEAD"], cwd=mpspdz)
    return env


def write_reports(run, env, args):
    report = {"environment": env, "tier": 1 if args.mpspdz else 0,
              "parties": args.parties if args.mpspdz else None,
              "members_seats": args.members_seats, "checks": run.checks}
    (run.out / "report.json").write_text(json.dumps(report, indent=1))
    lines = ["# Acceptance report", "",
             f"- Commit: `{env['git_commit']}`" + (" (uncommitted changes)" if env["git_dirty"]
                                                   else ""),
             f"- Host: {env['host']}, {env['cpus']} CPUs; {env['rustc']}; Python {env['python']}",
             f"- Date: {env['date']}",
             f"- Tier: {report['tier']}" + (f" (MPC committees of n = {args.parties}, MP-SPDZ "
                                            f"`{env.get('mpspdz_commit', '')[:10]}`)"
                                            if args.mpspdz else " (no MPC runs)")
             + (f"; T1.members-v2 at S = {args.members_seats} seats" if args.members_seats else ""),
             "", "| Check | Status | Features | Detail | Time |", "|---|---|---|---|---|"]
    for c in run.checks:
        lines.append(f"| `{c['id']}` | **{c['status']}** | {', '.join(c['features'])} | "
                     f"{c['detail']} | {c['seconds']} s |")
    failed = [c for c in run.checks if c["status"] == "FAIL"]
    ran = [c for c in run.checks if c["status"] != "NOT RUN"]
    not_run = len(run.checks) - len(ran)
    lines += ["", f"**Result: {'PASS' if not failed else 'FAIL'}** "
              f"({len(ran) - len(failed)}/{len(ran)} checks passed"
              + (f"; {not_run} not run" if not_run else "") + ")."]
    (run.out / "report.md").write_text("\n".join(lines) + "\n")
    return not failed


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default=None)
    ap.add_argument("--mpspdz", default=None, help="MP-SPDZ directory; enables tier 1")
    ap.add_argument("--parties", type=int, default=3)
    ap.add_argument("--members-seats", type=int, default=None,
                    help="T1.members-v2 at S seats, powers 3/2/2/2 (default: S = 5, powers 2/1/1/1)")
    ap.add_argument("--port-base", type=int, default=None,
                    help="first MPC port (default: random in 30000-49900); keep it and the ports "
                         "above it below 32768 on Linux, where the kernel's ephemeral ports start")
    ap.add_argument("--cometbft-bin", default=None,
                    help="directory with cometbft and qc-cometbft; enables tier 2")
    ap.add_argument("--only", default=None, help="run only these checks (comma-separated ids)")
    ap.add_argument("--quick", action="store_true",
                    help="skip T0.rust, T0.lint and T0.demo (for iterating on tier 1)")
    args = ap.parse_args()
    stamp = datetime.datetime.now().strftime("%Y%m%dT%H%M%S")
    out = pathlib.Path(args.out or REPO / "artifacts" / "product-acceptance" / stamp)
    run = Run(out)
    env = environment(args.mpspdz)

    only = set(args.only.split(",")) if args.only else None
    run.check("T0.build", lambda c: t0_build(run, c))
    for cid, fn in [("T0.rust", t0_rust), ("T0.lint", t0_lint), ("T0.scripts", t0_scripts),
                    ("T0.artifacts", t0_artifacts), ("T0.cli", t0_cli), ("T0.demo", t0_demo)]:
        if args.quick and cid in ("T0.rust", "T0.lint", "T0.demo"):
            run.record(cid, "NOT RUN", "--quick", 0)
            continue
        if only and cid not in only:
            run.record(cid, "NOT RUN", "--only", 0)
            continue
        run.check(cid, lambda c, fn=fn: fn(run, c))

    if args.mpspdz:
        mpc = Mpc(run, pathlib.Path(args.mpspdz).resolve(), args.parties, args.port_base,
                  args.members_seats)
        for cid, fn in [("T1.audit", t1_audit), ("T1.dealerless", t1_dealerless),
                        ("T1.rotation", t1_rotation), ("T1.handover", t1_handover),
                        ("T1.injection", t1_injection), ("T1.continuous", t1_continuous),
                        ("T1.equivocation", t1_equivocation), ("T1.members", t1_members),
                        ("T1.members-equivocation", t1_members_equivocation),
                        ("T1.members-abort", t1_members_abort), ("T1.members-v2", t1_members_v2)]:
            if only and cid not in only:
                run.record(cid, "NOT RUN", "--only", 0)
                continue
            run.check(cid, lambda c, fn=fn: fn(mpc, c))
    else:
        for cid in ("T1.audit", "T1.dealerless", "T1.rotation", "T1.handover", "T1.injection",
                    "T1.continuous", "T1.equivocation", "T1.members", "T1.members-equivocation",
                    "T1.members-abort", "T1.members-v2"):
            run.record(cid, "NOT RUN", "no --mpspdz given", 0)

    if args.cometbft_bin and args.mpspdz and (not only or "T2.cometbft" in only):
        bin_dir = pathlib.Path(args.cometbft_bin).resolve()
        run.check("T2.cometbft", lambda c: t2_cometbft(mpc, c, bin_dir))
    else:
        run.record("T2.cometbft", "NOT RUN", "needs --cometbft-bin and --mpspdz", 0)

    ok = write_reports(run, env, args)
    print(f"\nreport: {out / 'report.md'}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
