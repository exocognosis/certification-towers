#!/usr/bin/env python3
"""Plan 2 Part B Task 5 step 6 (fleet acceptance): judge a collected fleet run. DEVELOPMENT ONLY.

Reads what `fleet.py collect` fetched (host*.tgz, unpacked here into a temporary directory, or an
already unpacked tree) and checks, from the members' own records:

  ports        every member's ports.log (written by member.py run before each launch): each
               run's party ports port_base .. port_base + n - 1 lie inside --port-range (the
               fleet firewall), and every one of --members members left one
  bind         zero "Address already in use" in any member or service log
  certificates the first --certs checkpoint requests (svc/out/NNN-checkpoint.json) are accepted
  members      every member's own state holds each of those requests signed, all with the
               same signature (a member stores sigma only after it verified it under the
               epoch key and the message it derived itself)
  batch        mean seconds per S-attempt batch (seconds / ceil(attempts / S)) within
               --tolerance of --batch-seconds
  certified    every certificate entry has certified true (every member's node showed the
               epoch certified); with --no-chain the condition is reported as unavailable and
               left out, and the summary says so

  fleet_acceptance.py OUT [--port-range 28000-32000] [--members 16] [--certs 3]
                      [--parallel 4] [--batch-seconds 764] [--tolerance 0.10] [--no-chain]

Prints one JSON summary; exit 0 iff every condition held.
"""
import argparse
import json
import math
import pathlib
import sys
import tarfile
import tempfile

BIND_ERROR = "Address already in use"


def unpack(out):
    out = pathlib.Path(out)
    tgzs = sorted(out.glob("host*.tgz"))
    if not tgzs:
        return out
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="fleet-acceptance-"))
    for t in tgzs:
        with tarfile.open(t) as tar:
            # Member state dirs hold absolute symlinks into the MP-SPDZ install; the
            # judgement needs none of them, and the "data" filter refuses them.
            tar.extractall(tmp / t.stem, filter=lambda m, path: None if m.issym() or m.islnk()
                           else tarfile.data_filter(m, path))
    return tmp


def member_epoch_dirs(root):
    """{member state dir: epoch-0 dir} for every member state found (state.json beside it)."""
    return sorted(p.parent for p in root.rglob("epoch-0/state.json"))


def judge(root, a):
    lo, hi = (int(x) for x in a.port_range.split("-"))
    epochs = member_epoch_dirs(root)
    conditions, detail = {}, {"members_found": len(epochs)}

    # ports
    bad, logs = [], 0
    for e in epochs:
        path = e / "ports.log"
        if not path.exists():
            bad.append(f"{e}: no ports.log")
            continue
        logs += 1
        for line in path.read_text().splitlines():
            run = json.loads(line)
            first, last = run["port_base"], run["port_base"] + run["n"] - 1
            if first < lo or last > hi:
                bad.append(f"{e}: slot {run['slot']} ports {first}-{last} outside {lo}-{hi}")
    conditions["ports_in_range"] = logs == a.members and not bad
    detail["port_problems"] = bad[:20]

    # bind errors
    hits = 0
    for f in root.rglob("*"):
        if f.is_file() and f.suffix in (".log", ".out", ".err", ".json"):
            hits += f.read_text(errors="replace").count(BIND_ERROR)
    conditions["no_address_in_use"] = hits == 0
    detail["address_in_use"] = hits

    # certificates, in request order
    outs = sorted(root.rglob("svc/out/*-checkpoint.json"))
    entries = [json.loads(p.read_text()) for p in outs][:a.certs]
    names = [p.stem for p in outs][:a.certs]
    conditions["certificates"] = len(entries) == a.certs and all(e.get("accepted") is True for e in entries)
    detail["certificates"] = [{"request": n, "accepted": e.get("accepted"), "attempts": e.get("attempts"),
                               "seconds": e.get("seconds"), "certified": e.get("certified")}
                              for n, e in zip(names, entries)]

    # every member signed each, with one signature
    states = [json.loads((e / "state.json").read_text()) for e in epochs]
    unsigned = []
    for n in names:
        sigs = {(s.get("requests", {}).get(n) or {}).get("signature") if
                (s.get("requests", {}).get(n) or {}).get("signed") else None for s in states}
        if len(states) != a.members or None in sigs or len(sigs) != 1:
            unsigned.append(n)
    conditions["all_members_signed"] = bool(names) and not unsigned
    detail["requests_not_signed_alike_by_all"] = unsigned

    # per-batch time
    per_batch = [e["seconds"] / math.ceil(e["attempts"] / a.parallel)
                 for e in entries if e.get("seconds") and e.get("attempts")]
    mean = sum(per_batch) / len(per_batch) if per_batch else None
    conditions["batch_time"] = mean is not None and abs(mean - a.batch_seconds) <= a.tolerance * a.batch_seconds
    detail["mean_batch_seconds"] = round(mean, 1) if mean is not None else None

    # certified on chain
    if a.no_chain:
        detail["certified"] = "unavailable: no chain (--no-chain)"
    else:
        conditions["certified"] = bool(entries) and all(e.get("certified") is True for e in entries)
    return conditions, detail


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out")
    ap.add_argument("--port-range", default="28000-32000")
    ap.add_argument("--members", type=int, default=16)
    ap.add_argument("--certs", type=int, default=3)
    ap.add_argument("--parallel", type=int, default=4)
    ap.add_argument("--batch-seconds", type=float, default=764.0)
    ap.add_argument("--tolerance", type=float, default=0.10)
    ap.add_argument("--no-chain", action="store_true")
    a = ap.parse_args()
    conditions, detail = judge(unpack(a.out), a)
    ok = all(conditions.values())
    print(json.dumps({"ok": ok, "conditions": conditions, **detail}, indent=1))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
