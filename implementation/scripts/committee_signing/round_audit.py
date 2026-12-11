#!/usr/bin/env python3
"""Gate run 2 follow-up (proposed P2-R88): why was a checkpoint epoch slow, and what window
does a given S need. Reads only files members already write; contacts nothing.

  audit  From members' state directories (epoch-*/ports.log and state.json, collected from the
         hosts), per tower epoch: the signing windows k each member ran phase a and phase b in
         (from the slot, tower_certifier.slot_for). Verdict "rejection" when every member ran
         a and b in the same unbroken run of windows (each round failed only by rejection
         sampling, the last accepted); otherwise "lost-rounds", naming windows a member missed
         (desynced, e.g. a missed start slack), windows whose phase a never reached phase b
         (aborted), and gaps no member ran (skipped). ports.log is written before each launch
         and holds no exit code: a phase b that ran but aborted reads as a rejection.

  rates  Pooled acceptance of one run's members (state.json): per signed request, rounds =
         attempts / S; p_round with a Wilson 95 % interval and the per-attempt rate. Over the
         archived S = 4 fleet runs (gate24, gate63, step5, step6, gate48 runs 1 and 2,
         2026-11-15): 72 / 129 rounds, p_round 0.558, per attempt 0.185, consistent with the
         model's 0.583; gate48 run 2 alone (15 / 34) was an unlucky stretch.

  plan   For S parallel attempts per round (per-attempt acceptance p, measured 0.1965):
         p_round = 1 - (1 - p)^S. Latency of an epoch accepted in round k is
         attempt + 2 blocks + (k - 1) * window. The window (blocks) must hold the phase timeout
         plus a margin, else a missed start desyncs the next windows (dry run, 2026-11-14);
         without --blocks it is sized from max(attempt, phase timeout) + margin. Reports the
         rounds that fit the threshold, the chance an epoch exceeds it, and the chance a gate
         of N epochs fails p95 (more than N - ceil(0.95 N) slow epochs).

  round_audit.py audit --max-attempts 64 STATE_DIR ...
  round_audit.py plan --parallel 6 --attempt-s 800 --block-s 1.318 --phase-timeout-s 600
  round_audit.py plan --parallel 4 --batches 2 --attempt-s 718 --block-s 1.318 --phase-timeout-s 600

Batches (proposed P2-R89): with member.json "batches" b, each window runs b independent
S-attempt batches at once, effective S x b. audit adds, per batch, the windows it ran a and b in
and each window's first_accept_index; rates counts windows and per-batch outcomes; plan takes
--batches (attempt_s is then the wall time of the b batches together, contention included).
"""
import argparse
import json
import math
import pathlib
import sys

from tower_certifier import SLOT_BASE

P_ATTEMPT = 0.1965  # acceptance-rate probe 2026-11-14 (MPC model equals FIPS 204)
MARGIN_S = 120


def window_of(slot, max_attempts):
    """(tower epoch, window k, phase) of a signing slot (inverse of slot_for)."""
    idx, b = divmod(slot - SLOT_BASE, 2)
    epoch, k = divmod(idx, max_attempts)
    return epoch, k, "b" if b else "a"


def read_member(directory, max_attempts):
    runs, requests, batches = {}, {}, {}
    for epoch_dir in sorted(pathlib.Path(directory).glob("epoch-*")):
        state = epoch_dir / "state.json"
        if state.is_file():
            requests.update(json.loads(state.read_text()).get("requests", {}))
        log = epoch_dir / "ports.log"
        for line in log.read_text().splitlines() if log.is_file() else []:
            entry = json.loads(line)
            slot = entry["slot"]
            if slot < SLOT_BASE:
                continue  # setup (coin, keygen)
            epoch, k, phase = window_of(slot, max_attempts)
            runs.setdefault(epoch, {}).setdefault(k, set()).add(phase)
            if "batch" in entry:  # batches (P2-R89): one row per batch
                batches.setdefault(epoch, {}).setdefault(str(entry["batch"]), {}).setdefault(phase, set()).add(k)
    return runs, requests, batches


def audit(directories, max_attempts):
    members = [read_member(d, max_attempts) for d in directories]
    out = {}
    for epoch in sorted({e for runs, _, _ in members for e in runs}):
        per = [runs.get(epoch, {}) for runs, _, _ in members]
        windows = sorted({k for p in per for k in p})
        desynced = [k for k in windows if not all("a" in p.get(k, ()) for p in per)]
        aborted = [k for k in windows if k not in desynced and not all("b" in p[k] for p in per)]
        skipped = [k for k in range(windows[0], windows[-1] + 1) if k not in windows]
        names = {name for _, req, _ in members for name in req}
        request = f"rotation-{epoch}" if f"rotation-{epoch}" in names else f"tower-{epoch}"
        signed = any(req.get(request, {}).get("signed") for _, req, _ in members)
        out[epoch] = {"request": request, "signed": signed, "windows": windows, "rounds": len(windows),
                      "desynced_windows": desynced, "aborted_windows": aborted, "skipped_windows": skipped,
                      "verdict": "lost-rounds" if desynced or aborted or skipped else "rejection"}
        if any(epoch in b for _, _, b in members):
            out[epoch].update(batch_audit(members, epoch, request, max_attempts))
    return out


def batch_audit(members, epoch, request, max_attempts):
    """Per batch j (P2-R89): the windows every member ran its phase a and phase b in, the
    first_accept_index each window opened (from the members' batch_outcomes; null: aborted),
    and windows where some member ran batch j's phase a but not its phase b."""
    names = sorted({j for _, _, b in members for j in b.get(epoch, {})}, key=int)
    batches, without_b = {}, {}
    for j in names:
        ran = [b.get(epoch, {}).get(j, {}) for _, _, b in members]
        a = sorted(set.intersection(*(set(r.get("a", ())) for r in ran)))
        b_ = sorted(set.intersection(*(set(r.get("b", ())) for r in ran)))
        index = {}
        for _, req, _ in members:
            for o in req.get(request, {}).get("batch_outcomes", []):
                _, k, _ = window_of(o["slot"], max_attempts)
                if j in o["accept_index"]:
                    index.setdefault(str(k), o["accept_index"][j])
        batches[j] = {"a": a, "b": b_, "accept_index": dict(sorted(index.items(), key=lambda kv: int(kv[0])))}
        missing = sorted({k for r in ran for k in r.get("a", ()) if k not in r.get("b", ())})
        if missing:
            without_b[j] = missing
    return {"batches": batches, "batch_without_b": without_b}


def rates(directories, parallel, batches=1):
    """Pooled acceptance from members' state directories (one run or many): per signed
    request, rounds = attempts / S (phase a completions, alike on every member). A request is
    counted once per run directory set; give each run's members together. Wilson 95 %.
    With b batches (P2-R89) a round is one window of S x b attempts: rounds are the windows
    in the request's batch_outcomes where it has them (else attempts / (S b)), and per_batch
    counts each batch's opened outcomes (accepted, rejected, aborted) over those windows."""
    seen, outcomes = {}, {}
    for d in directories:
        for state in pathlib.Path(d).glob("epoch-*/state.json"):
            for rid, req in json.loads(state.read_text()).get("requests", {}).items():
                if isinstance(req, dict) and req.get("signed"):
                    if req.get("batch_outcomes"):
                        rounds = len(req["batch_outcomes"])
                        if rounds >= len(outcomes.get(rid, [])):
                            outcomes[rid] = req["batch_outcomes"]
                    else:
                        rounds = int(req.get("attempts", 0)) // (parallel * batches)
                    seen[rid] = max(seen.get(rid, 0), rounds)
    accepted = sum(1 for r in seen.values() if r >= 1)
    rounds = sum(r for r in seen.values() if r >= 1)
    p = accepted / rounds if rounds else float("nan")
    z = 1.96
    centre = (p + z * z / (2 * rounds)) / (1 + z * z / rounds) if rounds else p
    half = z * math.sqrt(p * (1 - p) / rounds + z * z / (4 * rounds * rounds)) / (1 + z * z / rounds) if rounds else 0
    out = {"accepted": accepted, "rounds": rounds, "p_round": p, "p_round_95": [centre - half, centre + half],
           "p_attempt": 1 - (1 - p) ** (1 / (parallel * batches))}
    if batches > 1:
        per = {}
        for record in (o for rid in sorted(outcomes) for o in outcomes[rid]):
            for j, index in record["accept_index"].items():
                count = per.setdefault(j, {"accepted": 0, "rejected": 0, "aborted": 0})
                count["aborted" if index is None else "accepted" if index else "rejected"] += 1
        out["per_batch"] = dict(sorted(per.items(), key=lambda kv: int(kv[0])))
    return out


def plan(parallel, attempt_s, block_s, phase_timeout_s, blocks=None, threshold_s=3600, epochs=24,
         p_attempt=P_ATTEMPT, batches=1):
    if blocks is None:
        blocks = math.ceil((max(attempt_s, phase_timeout_s) + MARGIN_S) / block_s)
    window_s = blocks * block_s
    if window_s < phase_timeout_s + MARGIN_S:
        raise ValueError(f"a {window_s:.0f} s window does not hold the phase timeout {phase_timeout_s} s "
                         f"+ {MARGIN_S} s: a missed start would desync the next windows")
    if window_s < attempt_s:
        # B must exceed one attempt (MemberAttempt); two batches on one host may take longer
        raise ValueError(f"a {window_s:.0f} s window does not hold one {attempt_s:.0f} s attempt: "
                         f"the next window's start would be missed")
    p_round = 1 - (1 - p_attempt) ** (parallel * batches)  # b batches: S x b attempts per window
    first = attempt_s + 2 * block_s
    rounds = 0
    while first + rounds * window_s <= threshold_s:
        rounds += 1
    p_slow = (1 - p_round) ** rounds
    allowed = epochs - math.ceil(0.95 * epochs)
    p_pass = sum(math.comb(epochs, j) * p_slow ** j * (1 - p_slow) ** (epochs - j) for j in range(allowed + 1))
    extra = {"batches": batches, "effective_parallel": parallel * batches} if batches > 1 else {}
    return {"parallel": parallel, **extra, "blocks": blocks, "window_s": round(window_s, 1), "p_round": round(p_round, 4),
            "latency_s": [round(first + j * window_s) for j in range(rounds + 1)], "rounds_within": rounds,
            "p_slow_epoch": round(p_slow, 5), "allowed_slow": allowed, "p_fail_gate": round(1 - p_pass, 4)}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    a = sub.add_parser("audit")
    a.add_argument("--max-attempts", type=int, required=True, help="max_attempts pinned in member.json")
    a.add_argument("dirs", nargs="+", help="members' state directories (holding epoch-*/)")
    r = sub.add_parser("rates")
    r.add_argument("--parallel", type=int, required=True)
    r.add_argument("--batches", type=int, default=1, help="batches per window (member.json batches)")
    r.add_argument("dirs", nargs="+", help="one run's members' state directories")
    p = sub.add_parser("plan")
    p.add_argument("--parallel", type=int, required=True)
    p.add_argument("--attempt-s", type=float, required=True, help="measured wall time of one attempt (a + b)")
    p.add_argument("--block-s", type=float, required=True)
    p.add_argument("--phase-timeout-s", type=float, required=True)
    p.add_argument("--blocks", type=int, default=None, help="attempt_blocks to check (default: sized)")
    p.add_argument("--threshold-s", type=float, default=3600)
    p.add_argument("--epochs", type=int, default=24)
    p.add_argument("--p-attempt", type=float, default=P_ATTEMPT)
    p.add_argument("--batches", type=int, default=1,
                   help="independent S-attempt batches run at once per window (P2-R89); --attempt-s is "
                        "then the wall time of a window's b batches together")
    args = ap.parse_args()
    if args.command == "audit":
        result = audit(args.dirs, args.max_attempts)
    elif args.command == "rates":
        result = rates(args.dirs, args.parallel, args.batches)
    else:
        try:
            result = plan(args.parallel, args.attempt_s, args.block_s, args.phase_timeout_s, args.blocks,
                          args.threshold_s, args.epochs, args.p_attempt, args.batches)
        except ValueError as e:
            sys.exit(f"round_audit: {e}")
    print(json.dumps(result, indent=1))


if __name__ == "__main__":
    main()
