#!/usr/bin/env python3
"""Adversarial scenario catalogue for the committee-signing prototype (one host).

Runs every attack scenario the prototype has a harness for, at a small n, and
writes one row per scenario: what was attempted, the expected outcome, the
observed outcome, where the run stopped, and the evidence files.

  handover-offset       a dealer deals value + e (uniform): the in-MPC key check must reject
  handover-shift        a dealer shifts s2 by a unit (undetectable by a check with secret t0)
  handover-consistent   a shift that satisfies A s1 + s2 = t; the range check must reject
  custody-stale-share   a departed custody validator deals its old share after churn
  equivocation          one member derived a different message: phase a must abort
                        before c~ is computed or opened
  coordinator-<input>   the coordinator gives phase b another c~, a challenge that is not
                        SampleInBall(c~), a wrong t0, or a wrong c t0 (S = 1): the MPC's
                        binding check must abort before the accept bit is opened
  inject-<name>         malicious-atlas-party-test.x: one party adds an error to a product
                        or an opening (malicious_injection.py); the honest parties must
                        abort before the protected value is opened
  inject-bin-<name>     the same for the binary circuit (--binary-machine, with
                        --theta binary): an AND, binary openings, and the daBit checks

The malicious protocol is secure with abort, not with identifiable abort: an abort
says that someone deviated, not who. The catalogue records attribution as "none".

  adversarial.py --mpspdz DIR --out DIR [--parties 3] [--protocol X] [--skip-injection]
                 [--binary-machine malicious-atlas-party-binchk-test.x]
"""
import argparse
import datetime
import json
import os
import pathlib
import re
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
CS = REPO / "scripts" / "committee_signing"
INJECTIONS = ["square", "validity", "adder", "keccak", "phase-b", "opening", "keygen", "handover"]
BINARY_INJECTIONS = ["bin-and", "bin-open", "bin-ctilde", "dabit-flip", "dabit-x", "dabit-flip-ctilde"]
TEST_MACHINE = "malicious-atlas-party-test.x"
# run_committee_signing.py --test-tamper-coordinator: the input changed, and the abort message
COORDINATOR = {"ctilde": "phase b was given another c~ than phase a computed",
               "challenge": "phase b was given a challenge that is not SampleInBall(c~)",
               "t0": "phase b was given a t0 that does not match the stored t",
               "ct0": "phase b was given a c t0 that does not match c and t0"}


def run(cmd, log, timeout=6 * 3600):
    t0 = time.time()
    with open(log, "w") as f:
        try:
            code = subprocess.run(cmd, cwd=str(REPO), stdout=f, stderr=subprocess.STDOUT,
                                  stdin=subprocess.DEVNULL, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    return code, round(time.time() - t0, 1), pathlib.Path(log).read_text(errors="replace")


def load(path):
    try:
        return json.loads(pathlib.Path(path).read_text())
    except (OSError, json.JSONDecodeError):
        return None


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--parties", type=int, default=3)
    ap.add_argument("--protocol", default="atlas-party.x", help="for the handover, custody and equivocation rows")
    ap.add_argument("--port", type=int, default=26000)
    ap.add_argument("--skip-injection", action="store_true")
    ap.add_argument("--skip-coordinator", action="store_true")
    ap.add_argument("--binary-machine", default=None,
                    help="also run the binary-circuit injections with this test build "
                         "(malicious-atlas-party-binchk-test.x)")
    ap.add_argument("--build-test-machine", action="store_true",
                    help=f"build {TEST_MACHINE} in --mpspdz if it is missing (make)")
    args = ap.parse_args(argv)
    out = pathlib.Path(args.out).resolve()
    (out / "adversarial").mkdir(parents=True, exist_ok=True)
    adv = out / "adversarial"
    mp = str(pathlib.Path(args.mpspdz).resolve())
    n, py = args.parties, sys.executable
    rows = []
    port = args.port

    def next_port():
        nonlocal port
        port += 3 * (n + 16)
        return port

    def record(row):
        row.update({"parties": n, "attribution": "none (secure with abort)",
                    "finished_at": datetime.datetime.now().isoformat(timespec="seconds")})
        rows.append(row)
        print(f"{row['scenario']:<24} expected {row['expected']:<34} observed {row['observed']:<40} "
              f"{'as expected' if row['as_expected'] else 'NOT AS EXPECTED'}", flush=True)

    base = [py, str(CS / "run_committee_signing.py"), "--mpspdz", mp, "--parties", str(n),
            "--protocol", args.protocol, "--reuse-compiled"]
    for scenario in ("offset", "shift", "consistent"):
        rep, log = adv / f"handover-{scenario}.json", adv / f"handover-{scenario}.log"
        code, wall, _ = run(base + ["--handover", scenario, "--port", str(next_port()), "--report", str(rep)], log)
        h = (load(rep) or {}).get("handover", {})
        observed = ("rejected by key check" if h.get("accepted") is False else
                    "ACCEPTED" if h.get("accepted") else f"no result (exit {code})")
        record({"scenario": f"handover-{scenario}", "protocol": args.protocol,
                "attempted": "a corrupt dealer deviates in the handover to the committee",
                "expected": "rejected by in-MPC key check", "observed": observed,
                "detail": {"residual_nonzero": h.get("residual_nonzero"),
                           "range_sums_nonzero": h.get("range_sums_nonzero"),
                           "residual_matches_prediction": h.get("residual_matches_prediction")},
                "as_expected": code == 0 and h.get("accepted") is False, "exit_code": code, "wall_s": wall,
                "evidence": [rep.name, log.name]})

    rep, log = adv / "custody-stale-share.json", adv / "custody-stale-share.log"
    code, wall, _ = run([py, str(CS / "custody_churn_run.py"), "--mpspdz", mp, "--parties", str(n),
                         "--protocol", args.protocol, "--epochs", "1", "--per-epoch", "1", "--reuse-compiled",
                         "--port", str(next_port()), "--report", str(rep)], log)
    epoch = ((load(rep) or {}).get("epochs") or [{}, {}])[-1]
    stale = epoch.get("stale_handover") or {}
    observed = ("rejected by key check, no key stored" if stale.get("accepted") is False
                and stale.get("key_stored") is False else
                "ACCEPTED" if stale.get("accepted") else f"no result (exit {code})")
    record({"scenario": "custody-stale-share", "protocol": args.protocol,
            "attempted": "a replaced custody validator deals its pre-churn share",
            "expected": "rejected by in-MPC key check", "observed": observed,
            "detail": {"residual_nonzero": stale.get("residual_nonzero"),
                       "honest_handover_after_accepted": (epoch.get("handover") or {}).get("accepted"),
                       "signature_after_verified": (epoch.get("sign") or {}).get("rustcrypto_verify")},
            "as_expected": stale.get("accepted") is False and stale.get("key_stored") is False and code == 0,
            "exit_code": code, "wall_s": wall, "evidence": [rep.name, log.name]})

    rep, log = adv / "equivocation.json", adv / "equivocation.log"
    code, wall, text = run(base + ["--test-equivocate-member", "1", "--max-attempts", "1",
                                   "--port", str(next_port()), "--report", str(rep)], log)
    aborted = "committee members disagree on the message" in text
    leaked = re.search(r"^attempt 0: accept=", text, re.M) is not None
    record({"scenario": "equivocation", "protocol": args.protocol,
            "attempted": "member 1 derived a different message to sign",
            "expected": "abort before c~ is opened",
            "observed": "aborted: members disagree on the message" if aborted else f"exit {code}, no abort seen",
            "detail": {"c_tilde_opened": leaked}, "as_expected": aborted and not leaked and code != 0,
            "exit_code": code, "wall_s": wall, "evidence": [log.name]})

    if not args.skip_coordinator:
        for kind, message in COORDINATOR.items():
            rep, log = adv / f"coordinator-{kind}.json", adv / f"coordinator-{kind}.log"
            code, wall, text = run(base + ["--mode", "audit", "--seed", "11" * 32, "--rnd", "03" * 32,
                                           "--max-attempts", "1", "--test-tamper-coordinator", kind,
                                           "--port", str(next_port()), "--report", str(rep)], log)
            aborted = message in text
            leaked = re.search(r"^attempt 0: accept=", text, re.M) is not None
            record({"scenario": f"coordinator-{kind}", "protocol": args.protocol,
                    "attempted": f"the coordinator gives phase b a wrong {kind} (S = 1)",
                    "expected": "abort before the accept bit is opened",
                    "observed": f"aborted: {message}" if aborted else f"exit {code}, no binding abort seen",
                    "detail": {"accept_opened": leaked}, "as_expected": aborted and not leaked and code != 0,
                    "exit_code": code, "wall_s": wall, "evidence": [log.name]})

    if not args.skip_coordinator and args.binary_machine:
        # theta = binary: phase a converts c~ to arithmetic shares and stores them, so the
        # substituted-c~ check applies there too.
        kind, message = "ctilde", COORDINATOR["ctilde"]
        rep, log = adv / "coordinator-binary-ctilde.json", adv / "coordinator-binary-ctilde.log"
        code, wall, text = run([py, str(CS / "run_committee_signing.py"), "--mpspdz", mp, "--parties", str(n),
                                "--protocol", args.binary_machine, "--theta", "binary", "--reuse-compiled",
                                "--mode", "audit", "--seed", "11" * 32, "--rnd", "03" * 32, "--max-attempts", "1",
                                "--test-tamper-coordinator", kind, "--port", str(next_port()),
                                "--report", str(rep)], log)
        aborted = message in text
        leaked = re.search(r"^attempt 0: accept=", text, re.M) is not None
        record({"scenario": "coordinator-binary-ctilde", "protocol": args.binary_machine,
                "attempted": "the coordinator gives phase b a wrong ctilde (S = 1, binary SHAKE256)",
                "expected": "abort before the accept bit is opened",
                "observed": f"aborted: {message}" if aborted else f"exit {code}, no binding abort seen",
                "detail": {"accept_opened": leaked}, "as_expected": aborted and not leaked and code != 0,
                "exit_code": code, "wall_s": wall, "evidence": [log.name]})

    if not args.skip_injection:
        machine = pathlib.Path(mp) / TEST_MACHINE
        if not machine.exists() and args.build_test_machine:
            jobs = str(max(1, (os.cpu_count() or 2) // 2))
            run(["make", "-C", mp, "-j", jobs, TEST_MACHINE], adv / "build-test-machine.log")
        if not machine.exists():
            record({"scenario": "inject-*", "protocol": TEST_MACHINE,
                    "attempted": "error injection by one party (malicious protocol)",
                    "expected": "abort before the protected opening", "observed": "not run: test machine missing",
                    "as_expected": False, "exit_code": None, "wall_s": 0,
                    "evidence": ["build-test-machine.log"] if (adv / "build-test-machine.log").exists() else []})
        else:
            rep, log = adv / "injection.json", adv / "injection.log"
            code, wall, _ = run([py, str(CS / "malicious_injection.py"), "--mpspdz", mp, "--parties", str(n),
                                 "--port", str(next_port()), "--report", str(rep), *INJECTIONS], log)
            runs = {r["scenario"]: r for r in (load(rep) or {}).get("runs", [])}
            for name in INJECTIONS:
                r = runs.get(name)
                observed = (f"aborted before {r['must_abort_before']} ({r.get('reason')})" if r and r.get("aborted")
                            else "NOT ABORTED" if r else f"no result (exit {code})")
                record({"scenario": f"inject-{name}", "protocol": TEST_MACHINE,
                        "attempted": "party 1 adds an error to one product or opening",
                        "expected": f"abort before {r['must_abort_before']}" if r else "abort",
                        "observed": observed, "detail": {"opened": (r or {}).get("opened")},
                        "as_expected": bool(r and r.get("as_expected")), "exit_code": code,
                        "wall_s": wall, "evidence": [rep.name, log.name]})

    if args.binary_machine and not args.skip_injection:
        machine = pathlib.Path(mp) / args.binary_machine
        if not machine.exists():
            record({"scenario": "inject-bin-*", "protocol": args.binary_machine,
                    "attempted": "error injection by one party (binary circuit)",
                    "expected": "abort before c~ is opened", "observed": "not run: test machine missing",
                    "as_expected": False, "exit_code": None, "wall_s": 0, "evidence": []})
        else:
            rep, log = adv / "injection-binary.json", adv / "injection-binary.log"
            code, wall, _ = run([py, str(CS / "malicious_injection.py"), "--mpspdz", mp, "--parties", str(n),
                                 "--protocol", args.binary_machine, "--theta", "binary",
                                 "--port", str(next_port()), "--report", str(rep), *BINARY_INJECTIONS], log)
            runs = {r["scenario"]: r for r in (load(rep) or {}).get("runs", [])}
            for name in BINARY_INJECTIONS:
                r = runs.get(name)
                observed = (f"aborted before {r['must_abort_before']} ({r.get('reason')})" if r and r.get("aborted")
                            else "NOT ABORTED" if r else f"no result (exit {code})")
                record({"scenario": f"inject-{name}", "protocol": args.binary_machine,
                        "attempted": "party 1 corrupts the binary circuit (AND, binary opening or daBit)",
                        "expected": f"abort before {r['must_abort_before']}" if r else "abort",
                        "observed": observed, "detail": {"opened": (r or {}).get("opened")},
                        "as_expected": bool(r and r.get("as_expected")), "exit_code": code,
                        "wall_s": wall, "evidence": [rep.name, log.name]})

    (out / "adversarial.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    lines = ["# Adversarial scenario catalogue", "",
             f"One host, n = {n}. Internal, unreviewed. Attribution: none; the malicious protocol is "
             "secure with abort, so an abort shows that a party deviated, not which one.", "",
             "| scenario | protocol | attempted | expected | observed | as expected |", "|---|---|---|---|---|---|"]
    for r in rows:
        lines.append(f"| {r['scenario']} | {r['protocol']} | {r['attempted']} | {r['expected']} | "
                     f"{r['observed']} | {'yes' if r['as_expected'] else '**no**'} |")
    (out / "adversarial.md").write_text("\n".join(lines) + "\n")
    ok = all(r["as_expected"] for r in rows)
    print(f"{sum(r['as_expected'] for r in rows)} of {len(rows)} scenarios as expected; "
          f"{out / 'adversarial.md'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
