#!/usr/bin/env python3
"""Decide one evidence cell's verdict from its files alone (standard library only).

  verdict.py CELL_DIR [--pinned COMMIT] [--write]

Reads cell.json, build.json, SHA256SUMS, verification.jsonl and the tier's results,
applies the pass criteria of docs/evidence/METHODOLOGY.md, and prints the verdict.
--write also writes CELL_DIR/verdict.json. A reviewer reruns this on a returned cell
(or on their own rerun) and gets the same verdict from the same files.

Verdicts: PASS (every check holds), FAIL (a check failed), INCOMPLETE (a file the
tier needs is missing, or a required run was skipped).
"""
import argparse
import hashlib
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import matrix as M  # noqa: E402

EXCLUDED = ("SHA256SUMS", "verdict.json")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_json(path):
    try:
        return json.loads(pathlib.Path(path).read_text())
    except (OSError, json.JSONDecodeError):
        return None


def load_jsonl(path):
    try:
        text = pathlib.Path(path).read_text()
    except OSError:
        return None
    rows = []
    for line in text.splitlines():
        line = line.strip()
        if line:
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    return rows


class Checks:
    def __init__(self):
        self.rows = []
        self.missing = []

    def add(self, name, ok, detail=None):
        self.rows.append({"check": name, "ok": bool(ok), "detail": detail})

    def need(self, name, value):
        """Record a missing input; returns the value (None when missing)."""
        if value is None:
            self.missing.append(name)
        return value


def check_build(cell, checks, pinned):
    build = checks.need("build.json", load_json(cell / "build.json"))
    meta = checks.need("cell.json", load_json(cell / "cell.json"))
    if build is None or meta is None:
        return
    repo = build.get("repo") or {}
    commit = repo.get("commit")
    want = pinned or meta.get("commit")
    checks.add("build: repository commit is the pinned commit", commit and commit == want,
               {"commit": commit, "pinned": want})
    checks.add("build: repository clean", repo.get("dirty") is False,
               {"modified_files": repo.get("modified_files")})
    applied = build.get("patches_applied") or {}
    checks.add("build: every MP-SPDZ patch applied", bool(applied) and all(applied.values()), applied)
    machines = build.get("mpspdz_machines_sha256") or {}
    needed = set(meta.get("machines") or [])
    checks.add("build: every machine the cell ran is hashed", needed <= set(machines),
               {"missing": sorted(needed - set(machines))})


def check_sums(cell, checks):
    sums = cell / "SHA256SUMS"
    if not sums.exists():
        checks.need("SHA256SUMS", None)
        return
    listed = {}
    for line in sums.read_text().splitlines():
        if line.strip():
            digest, rel = line.split("  ", 1)
            listed[rel] = digest
    bad = [rel for rel, d in listed.items() if not (cell / rel).is_file() or sha256_file(cell / rel) != d]
    present = {p.relative_to(cell).as_posix() for p in cell.rglob("*") if p.is_file()}
    unlisted = sorted(rel for rel in present - set(listed)
                      if rel not in EXCLUDED and not rel.endswith(".tar.gz"))
    checks.add("checksums: every file matches SHA256SUMS", not bad and not unlisted,
               {"mismatched": bad, "unlisted": unlisted, "files": len(listed)})


def check_verification(cell, checks, min_signatures):
    rows = checks.need("verification.jsonl", load_jsonl(cell / "verification.jsonl"))
    if rows is None:
        return
    sigs = [r for r in rows if "signature_sha256" in r]
    controls = [r for r in rows if str(r.get("source", "")).startswith("negative-control")]
    both = [r for r in sigs if r.get("rustcrypto_ml_dsa") is True and r.get("openssl_ml_dsa") is True]
    checks.add("verification: every signature accepted by RustCrypto and by OpenSSL",
               len(sigs) >= min_signatures and len(both) == len(sigs),
               {"signatures": len(sigs), "accepted_by_both": len(both), "required": min_signatures,
                "openssl_unavailable": sum(r.get("openssl_ml_dsa") == "unavailable" for r in sigs)})
    checks.add("verification: tampered signature rejected by both verifiers",
               bool(controls) and all(c.get("rustcrypto_ml_dsa") is False and c.get("openssl_ml_dsa") is False
                                      for c in controls), {"controls": len(controls)})
    return len(sigs)


def latest_by_key(rows):
    latest = {}
    for r in rows:
        if not r.get("preflight"):
            latest[r.get("key")] = r
    return latest


def sweep_metrics(r):
    keep = ("rounds_per_attempt", "mb_per_party_per_attempt", "wall_per_attempt_s", "peak_rss_party_mb",
            "peak_rss_total_mb", "threads_per_party", "attempts", "wall_total_s")
    return {k: r.get(k) for k in keep if r.get(k) is not None}


def check_sweep(cell, checks, n, tier):
    rows = checks.need("results.jsonl", load_jsonl(cell / "results.jsonl"))
    if rows is None:
        return {}, 0
    latest = latest_by_key(rows)
    metrics = {}
    for key in M.sweep_keys(n, tier):
        r = latest.get(key)
        if r is None:
            checks.missing.append(f"run {key}")
            continue
        if r.get("status") == "skipped":
            checks.missing.append(f"run {key} (skipped: {r.get('reason')})")
            continue
        if tier == "correctness":
            ok = r.get("success") and r.get("byte_identical") is True and r.get("signature_verified") is True
            checks.add(f"{key}: signature byte-identical to FIPS 204 and verified", ok,
                       {"python_reference": r.get("matches_python_reference"),
                        "rust_reference": r.get("matches_rust_reference"), "error": r.get("error")})
        else:
            ok = r.get("success") and r.get("signature_verified") is True
            checks.add(f"{key}: random-mode signature produced and verified", ok, {"error": r.get("error")})
        metrics[key] = sweep_metrics(r)
    return metrics, len(M.sweep_keys(n, tier))


def check_adversarial(cell, checks):
    rows = checks.need("adversarial.jsonl", load_jsonl(cell / "adversarial.jsonl"))
    if rows is None:
        return {}
    seen = {r["scenario"]: r for r in rows}
    for name in M.CATALOGUE:
        r = seen.get(name)
        if r is None:
            checks.missing.append(f"scenario {name}")
            continue
        checks.add(f"{name}: {r.get('expected')}", r.get("as_expected") is True, {"observed": r.get("observed")})
    extra = sorted(set(seen) - set(M.CATALOGUE))
    if extra:
        checks.add("adversarial: no scenario outside the catalogue failed",
                   all(seen[s].get("as_expected") for s in extra), {"extra": extra})
    return {name: seen[name].get("wall_s") for name in seen}


def check_churn(cell, checks):
    report = checks.need("custody report", load_json(cell / "extra" / "custody-churn.json"))
    demo = checks.need("churn.json", load_json(cell / "churn.json"))
    metrics = {}
    if report is not None:
        epochs = report.get("epochs") or []
        checks.add("custody: every epoch handed over, signed and verified",
                   report.get("all_checks_passed") is True and len(epochs) == M.CHURN_EPOCHS + 1
                   and all(e.get("ok") for e in epochs), {"epochs": len(epochs)})
        stale = [e.get("stale_handover") or {} for e in epochs[1:]]
        checks.add("custody: every departed validator's old share rejected, no key stored",
                   len(stale) == M.CHURN_EPOCHS and all(s.get("accepted") is False and s.get("key_stored") is False
                                                        for s in stale), {"stale_handovers": len(stale)})
        leaf = report.get("leaf_arity")
        changed = [c for e in epochs for c in e.get("shares_changed") or []]
        checks.add("custody: shares changed per replacement at most the leaf arity",
                   leaf is not None and changed and max(changed) <= leaf, {"max": max(changed or [0]), "leaf": leaf})
        metrics["custody"] = {"validators": report.get("validators"), "shape": report.get("shape"),
                              "max_shares_changed": max(changed or [0]), "wall_s": report.get("wall_s")}
    if demo is not None:
        checks.add("churn demo (structural): all checks passed, at most the leaf arity per replacement",
                   demo.get("all_checks_passed") is True and demo.get("max_shares_changed", 1e9) <= demo.get("leaf_arity", 0),
                   {"validators": demo.get("validators"), "max_shares_changed": demo.get("max_shares_changed")})
        metrics["churn_demo"] = {"validators": demo.get("validators"), "replacements": demo.get("replacements"),
                                 "max_shares_changed": demo.get("max_shares_changed")}
    return metrics, M.CHURN_EPOCHS + 1


def decide(cell, pinned=None):
    cell = pathlib.Path(cell)
    meta = load_json(cell / "cell.json") or {}
    n, tier = meta.get("n"), meta.get("tier")
    checks = Checks()
    if n is None or tier not in M.TIERS:
        checks.missing.append("cell.json with n and tier")
        return finish(cell, meta, checks, {})
    check_build(cell, checks, pinned)
    check_sums(cell, checks)
    metrics, min_sigs = {}, 0
    if tier in ("correctness", "scale"):
        metrics, min_sigs = check_sweep(cell, checks, n, tier)
    elif tier == "adversarial":
        metrics = check_adversarial(cell, checks)
    elif tier == "churn":
        metrics, min_sigs = check_churn(cell, checks)
    if tier != "adversarial":
        check_verification(cell, checks, min_sigs)
    return finish(cell, meta, checks, metrics)


def finish(cell, meta, checks, metrics):
    failed = [c["check"] for c in checks.rows if not c["ok"]]
    verdict = "INCOMPLETE" if checks.missing else ("FAIL" if failed or not checks.rows else "PASS")
    return {"cell": cell.name, "n": meta.get("n"), "tier": meta.get("tier"), "commit": meta.get("commit"),
            "verdict": verdict, "missing": checks.missing, "failed": failed, "checks": checks.rows,
            "metrics": metrics, "label": "internal, unreviewed; one host"}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cells", nargs="+")
    ap.add_argument("--pinned", default=None, help="require this repository commit (default: cell.json's)")
    ap.add_argument("--write", action="store_true", help="write CELL/verdict.json")
    args = ap.parse_args(argv)
    worst = 0
    for c in args.cells:
        v = decide(c, args.pinned)
        if args.write:
            (pathlib.Path(c) / "verdict.json").write_text(json.dumps(v, indent=1) + "\n")
        print(f"{v['cell']}: {v['verdict']}" + (f"; missing {v['missing']}" if v["missing"] else "")
              + (f"; failed {v['failed']}" if v["failed"] else ""))
        worst = max(worst, {"PASS": 0, "FAIL": 1, "INCOMPLETE": 2}[v["verdict"]])
    return worst


if __name__ == "__main__":
    sys.exit(main())
