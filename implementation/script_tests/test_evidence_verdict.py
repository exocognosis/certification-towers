"""verdict.py decides a cell from its files: PASS, FAIL or INCOMPLETE."""
import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "evidence"))
sys.path.insert(0, str(ROOT / "scripts" / "desktop"))
import collect_evidence as CE  # noqa: E402
import matrix as M  # noqa: E402
import verdict as V  # noqa: E402

COMMIT = "a" * 40


def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(obj if isinstance(obj, str) else json.dumps(obj))


def jsonl(rows):
    return "".join(json.dumps(r) + "\n" for r in rows)


def make_cell(root, n, tier, **over):
    cell = root / M.cell_name(n, tier)
    machines = over.get("machines", [M.SEMI_HONEST, M.MALICIOUS, M.BINCHK, "malicious-atlas-party-test.x",
                                     M.BINCHK_TEST])
    write(cell / "cell.json", {"n": n, "tier": tier, "commit": COMMIT, "machines": machines})
    write(cell / "build.json", {"repo": {"commit": over.get("build_commit", COMMIT), "dirty": over.get("dirty", False)},
                                "patches_applied": {"p.patch": True},
                                "mpspdz_machines_sha256": {m: "0" for m in machines}})
    sig = {"signature_sha256": "s", "rustcrypto_ml_dsa": True, "openssl_ml_dsa": over.get("openssl", True)}
    control = {"source": "negative-control (x)", "rustcrypto_ml_dsa": False, "openssl_ml_dsa": False}
    if tier in ("correctness", "scale"):
        rows = []
        for key in M.sweep_keys(n, tier):
            rows.append({"key": key, "status": "ok", "success": True, "signature_verified": True,
                         "byte_identical": True if tier == "correctness" else None, "rounds_per_attempt": 10})
        if over.get("skip_last"):
            rows[-1] = {"key": rows[-1]["key"], "status": "skipped", "success": False, "reason": "memory"}
        if over.get("not_identical"):
            rows[0]["byte_identical"] = False
        write(cell / "results.jsonl", jsonl(rows))
        write(cell / "verification.jsonl", jsonl([sig] * len(rows) + [control]))
    elif tier == "adversarial":
        rows = [{"scenario": s, "expected": "abort", "observed": "aborted", "as_expected": True} for s in M.CATALOGUE]
        if over.get("drop_scenario"):
            rows = rows[1:]
        if over.get("unexpected"):
            rows[0]["as_expected"] = False
        write(cell / "adversarial.jsonl", jsonl(rows))
    elif tier == "churn":
        epochs = [{"epoch": 0, "ok": True, "shares_changed": []}] + [
            {"epoch": e, "ok": True, "shares_changed": [3, 3],
             "stale_handover": {"accepted": over.get("stale_accepted", False), "key_stored": False}}
            for e in range(1, M.CHURN_EPOCHS + 1)]
        write(cell / "extra" / "custody-churn.json", {"all_checks_passed": True, "epochs": epochs, "leaf_arity": 3,
                                                      "validators": 135})
        write(cell / "churn.json", {"all_checks_passed": True, "leaf_arity": 5, "max_shares_changed": 5,
                                    "validators": 10125})
        write(cell / "verification.jsonl", jsonl([sig] * len(epochs) + [control]))
    CE.write_sums(cell)
    return cell


class VerdictTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_every_tier_passes_when_complete(self):
        for tier in M.TIERS:
            for n in (63, 191):
                v = V.decide(make_cell(self.root / f"{tier}{n}", n, tier))
                self.assertEqual(v["verdict"], "PASS", (tier, n, v["failed"], v["missing"]))

    def test_binary_semi_honest_only_up_to_127(self):
        self.assertIn("n127-atlas-audit-binary", M.sweep_keys(127, "correctness"))
        self.assertNotIn("n191-atlas-audit-binary", M.sweep_keys(191, "correctness"))
        self.assertIn("n191-malicious-atlas-binchk-random-binary", M.sweep_keys(191, "scale"))

    def test_wrong_commit_or_dirty_fails(self):
        self.assertEqual(V.decide(make_cell(self.root, 63, "correctness", build_commit="b" * 40))["verdict"], "FAIL")
        self.assertEqual(V.decide(make_cell(self.root / "d", 63, "correctness", dirty=True))["verdict"], "FAIL")

    def test_tampered_file_fails(self):
        cell = make_cell(self.root, 63, "correctness")
        (cell / "results.jsonl").write_text((cell / "results.jsonl").read_text() + "\n")
        v = V.decide(cell)
        self.assertEqual(v["verdict"], "FAIL")
        self.assertTrue(any("SHA256SUMS" in f for f in v["failed"]))

    def test_unlisted_file_fails(self):
        cell = make_cell(self.root, 63, "scale")
        (cell / "planted.txt").write_text("x")
        self.assertEqual(V.decide(cell)["verdict"], "FAIL")

    def test_one_verifier_is_not_enough(self):
        v = V.decide(make_cell(self.root, 63, "correctness", openssl="unavailable"))
        self.assertEqual(v["verdict"], "FAIL")

    def test_not_byte_identical_fails(self):
        self.assertEqual(V.decide(make_cell(self.root, 63, "correctness", not_identical=True))["verdict"], "FAIL")

    def test_skipped_run_is_incomplete(self):
        v = V.decide(make_cell(self.root, 255, "correctness", skip_last=True))
        self.assertEqual(v["verdict"], "INCOMPLETE")

    def test_adversarial_missing_or_unexpected(self):
        self.assertEqual(V.decide(make_cell(self.root, 63, "adversarial", drop_scenario=True))["verdict"],
                         "INCOMPLETE")
        self.assertEqual(V.decide(make_cell(self.root / "u", 63, "adversarial", unexpected=True))["verdict"], "FAIL")

    def test_stale_share_accepted_fails(self):
        self.assertEqual(V.decide(make_cell(self.root, 63, "churn", stale_accepted=True))["verdict"], "FAIL")

    def test_verdict_json_is_not_checksummed(self):
        cell = make_cell(self.root, 63, "scale")
        (cell / "verdict.json").write_text("{}")
        self.assertEqual(V.decide(cell)["verdict"], "PASS")


if __name__ == "__main__":
    unittest.main()
