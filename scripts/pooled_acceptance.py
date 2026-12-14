#!/usr/bin/env python3
"""Pooled acceptance rate AccMeas from the per-attempt table in data/acceptance-pooled/.

Every committee attempt with a logged accept bit, random mode, 2026-10-01 to 11-03,
semi-honest and malicious-with-abort pooled (both run the same rejection sampling),
deduplicated by the opened challenge seed c~. Each source run ends at its first accept.

Run:  python3 -I pooled_acceptance.py [../data/acceptance-pooled/attempts.csv]

Checks that the table has one row per distinct c~ prefix and reproduces the
MEASURED["accept_count"] that paper_numbers.py turns into \\AccMeas and \\AccLow.
"""
import csv, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import paper_numbers as P  # noqa: E402


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "data", "acceptance-pooled", "attempts.csv")
    rows = list(csv.DictReader(open(path)))
    n, k = len(rows), sum(int(r["accept"]) for r in rows)
    assert len({r["c_tilde_prefix"] for r in rows}) == n, "duplicate c~ prefix"
    runs = Counter(r["source"] for r in rows)
    accepts = Counter(r["source"] for r in rows if r["accept"] == "1")
    assert all(accepts[s] == 1 for s in runs), "a run without exactly one accept"
    assert (k, n) == P.MEASURED["accept_count"], f"table gives {k}/{n}, paper_numbers has {P.MEASURED['accept_count']}"
    print(f"{n} attempts in {len(runs)} runs, {k} accepted: p = {k / n:.3f}, "
          f"Wilson 95% lower bound {P.wilson_lower(k, n):.3f}")
    for proto in sorted({r["protocol"] for r in rows}):
        sub = [r for r in rows if r["protocol"] == proto]
        kk = sum(int(r["accept"]) for r in sub)
        print(f"  {proto}: {kk}/{len(sub)} = {kk / len(sub):.3f}")
    by_n = Counter(r["n"] for r in rows)
    print("  attempts by n:", dict(sorted(by_n.items(), key=lambda t: int(t[0]))))


if __name__ == "__main__":
    main()
