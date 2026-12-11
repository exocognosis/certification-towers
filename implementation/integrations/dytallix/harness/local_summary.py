#!/usr/bin/env python3
"""Summarise local_run.py outputs and export the publishable part of each run.

For each RUN directory (local_run.py --out): the gate verdict (scripts/gate/gate_verdict.py on the
chain's status trail), per-boundary latency, the certified heights the chain actually recorded (a
boundary can be covered by a later certificate without being signed itself), and from every member's attempt log the attempts,
accepted signatures, missed windows, window-deadline cut-offs and refusals (κ_max among them).

--export DIR copies, per run, only: run.json, verdict.json, devnet-status.jsonl and the members'
*.attempts.jsonl (decisions and timings; no key material). Member state directories hold key shares
and are never copied.

  local_summary.py RUN [RUN ...] [--export DIR] [--markdown]
"""
import argparse
import json
import pathlib
import shutil
import statistics


def rows(path):
    out = []
    if path.is_file():
        for line in path.read_text().splitlines():
            try:
                out.append(json.loads(line))
            except ValueError:
                pass
    return out


def summarise(run):
    meta = json.loads((run / "run.json").read_text()) if (run / "run.json").is_file() else {}
    try:
        verdict = json.loads((run / "verdict.json").read_text())
    except (OSError, ValueError):
        verdict = {}
    attempts = sorted((run / "run" / "committee").glob("metrics-member-*.attempts.jsonl"))
    member0 = rows(attempts[0]) if attempts else []
    phases = [r for r in member0 if r.get("event") == "phase"]
    events = [r for f in attempts for r in rows(f)]
    refusals = [r for r in events if r.get("event") in ("run_refused", "check_refused")]
    signed, prev = [], None  # certified heights the chain recorded, in order: boundaries signed themselves
    for r in rows(run / "run" / "devnet" / "work" / "devnet-status.jsonl"):
        c = (r.get("tower") or {}).get("certified_height")
        if c and c != prev:
            signed.append(c)
            prev = c
    return {
        "run": run.name,
        "implementation_commit": meta.get("implementation_commit", "")[:7],
        "window_deadline": meta.get("window_deadline"),
        "attempt_blocks": meta.get("attempt_blocks"), "start_slack": meta.get("attempt_start_slack"),
        "epoch_length": meta.get("epoch_length"), "block_s": verdict.get("block_s_overall"),
        "fault": meta.get("late") and f"late {meta['late']}" or meta.get("offline") and f"offline {meta['offline']}"
        or (meta.get("kappa_max") is not None and f"kappa_max {meta['kappa_max']}") or "none",
        "certified": verdict.get("certified"), "skipped": len(verdict.get("skipped") or []),
        "signed_heights": signed,
        "median_s": verdict.get("median_s"), "p95_s": verdict.get("p95_s"), "max_s": verdict.get("max_s"),
        "attempts_member0": sum(1 for r in phases if r["phase"] == "a"),
        "accepted": sum(1 for r in phases if r.get("accepted")),
        "missed_windows_all_members": sum(1 for r in events if r.get("event") == "missed_window"),
        "window_ended_all_members": sum(1 for r in events if r.get("event") == "window_ended"),
        "kappa_refusals_all_members": sum(1 for r in refusals if "kappa_max" in str(r.get("error", ""))),
        "latency_per_boundary": [(b.get("boundary"), b.get("latency_s")) for b in verdict.get("per_boundary") or []],
        "phase_a_median_s": statistics.median([r["s"] for r in phases if r["phase"] == "a"]) if phases else None,
        "phase_b_median_s": statistics.median([r["s"] for r in phases if r["phase"] == "b"]) if phases else None,
    }


def export(run, dest):
    d = dest / run.name
    d.mkdir(parents=True, exist_ok=True)
    for src in (run / "run.json", run / "verdict.json", run / "run" / "devnet" / "work" / "devnet-status.jsonl"):
        if src.is_file():
            shutil.copy2(src, d / src.name)
    for f in (run / "run" / "committee").glob("metrics-member-*.attempts.jsonl"):
        shutil.copy2(f, d / f.name)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("runs", nargs="+", type=pathlib.Path)
    ap.add_argument("--export", type=pathlib.Path, default=None)
    ap.add_argument("--markdown", action="store_true")
    a = ap.parse_args()
    table = [summarise(r) for r in a.runs]
    if a.export:
        for r in a.runs:
            export(r, a.export)
        (a.export / "summary.json").write_text(json.dumps(table, indent=1))
    if a.markdown:
        cols = ["run", "fault", "window_deadline", "start_slack", "certified", "signed_heights", "skipped",
                "latency_per_boundary", "attempts_member0", "accepted", "missed_windows_all_members", "window_ended_all_members",
                "kappa_refusals_all_members"]
        print("| " + " | ".join(cols) + " |")
        print("|" + "---|" * len(cols))
        for t in table:
            print("| " + " | ".join(str(t[c]) for c in cols) + " |")
    else:
        print(json.dumps(table, indent=1))


if __name__ == "__main__":
    main()
