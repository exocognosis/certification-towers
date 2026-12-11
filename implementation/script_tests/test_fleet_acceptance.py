"""fleet_acceptance.py (Plan 2 Part B Task 5 step 6): each pass condition, judged from a
synthetic collected fleet run, holds on a good run and fails on its own defect."""

import json
import pathlib
import subprocess
import sys
import tarfile
import tempfile
import unittest

SCRIPT = pathlib.Path(__file__).resolve().parents[1] / "scripts" / "committee_signing" / "fleet_acceptance.py"
SIG = "ab" * 3309


class FleetAcceptanceTest(unittest.TestCase):
    MEMBERS, CERTS = 4, 3

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.dir.name) / "run"
        out = self.root / "svc" / "out"
        out.mkdir(parents=True)
        names = [f"{i:03d}-checkpoint" for i in range(self.CERTS)]
        for n in names:  # 2 batches of S = 4 at 760 s each
            (out / f"{n}.json").write_text(json.dumps(
                {"accepted": True, "attempts": 8, "seconds": 1520.0, "certified": True}))
        for m in range(self.MEMBERS):
            e = self.root / f"member-{m}-state" / "epoch-0"
            e.mkdir(parents=True)
            (e / "state.json").write_text(json.dumps(
                {"requests": {n: {"signed": True, "signature": SIG} for n in names}}))
            (e / "ports.log").write_text("".join(json.dumps({"slot": s, "port_base": 28000 + 5 * s, "n": 4}) + "\n"
                                                 for s in range(4)))
        (self.root / "service.log").write_text("request 000-checkpoint: checkpoint signed\n")

    def tearDown(self):
        self.dir.cleanup()

    def judge(self, *extra, path=None):
        p = subprocess.run([sys.executable, str(SCRIPT), str(path or self.root), "--members", str(self.MEMBERS),
                            "--certs", str(self.CERTS), *extra], capture_output=True, text=True)
        return p.returncode, json.loads(p.stdout)

    def assert_only_fails(self, condition, *extra):
        code, s = self.judge(*extra)
        self.assertEqual(code, 1, s)
        self.assertEqual([k for k, v in s["conditions"].items() if not v], [condition], s)

    def state(self, m):
        return self.root / f"member-{m}-state" / "epoch-0"

    def test_a_good_run_passes(self):
        code, s = self.judge()
        self.assertEqual(code, 0, s)
        self.assertEqual(s["mean_batch_seconds"], 760.0)

    def test_collected_tarballs_are_unpacked(self):
        out = pathlib.Path(self.dir.name) / "out"
        out.mkdir()
        with tarfile.open(out / "host0.tgz", "w:gz") as t:
            t.add(self.root, arcname="root/gate-run")
        code, s = self.judge(path=out)
        self.assertEqual(code, 0, s)

    def test_a_port_outside_the_firewall_range_fails(self):
        with (self.state(2) / "ports.log").open("a") as f:
            f.write(json.dumps({"slot": 9, "port_base": 31998, "n": 4}) + "\n")
        self.assert_only_fails("ports_in_range")

    def test_a_port_below_the_range_fails(self):
        (self.state(1) / "ports.log").write_text(json.dumps({"slot": 0, "port_base": 27999, "n": 4}) + "\n")
        self.assert_only_fails("ports_in_range")

    def test_a_member_without_ports_log_fails(self):
        (self.state(3) / "ports.log").unlink()
        self.assert_only_fails("ports_in_range")

    def test_a_missing_member_fails(self):
        import shutil
        shutil.rmtree(self.root / "member-3-state")
        code, s = self.judge()
        self.assertEqual(code, 1)
        self.assertFalse(s["conditions"]["ports_in_range"])
        self.assertFalse(s["conditions"]["all_members_signed"])
        self.assertEqual(s["members_found"], 3)

    def test_address_in_use_anywhere_fails(self):
        (self.state(0) / "P1.err").write_text("bind: Address already in use\n")
        self.assert_only_fails("no_address_in_use")

    def test_a_rejected_or_missing_certificate_fails(self):
        p = self.root / "svc" / "out" / "001-checkpoint.json"
        p.write_text(json.dumps({**json.loads(p.read_text()), "accepted": False}))
        self.assert_only_fails("certificates")
        p.unlink()
        code, s = self.judge()
        self.assertFalse(s["conditions"]["certificates"])

    def test_a_member_that_did_not_sign_or_signed_differently_fails(self):
        st = json.loads((self.state(2) / "state.json").read_text())
        st["requests"]["001-checkpoint"]["signature"] = "cd" * 3309
        (self.state(2) / "state.json").write_text(json.dumps(st))
        self.assert_only_fails("all_members_signed")
        st["requests"]["001-checkpoint"] = {"signed": False, "signature": SIG}
        (self.state(2) / "state.json").write_text(json.dumps(st))
        self.assert_only_fails("all_members_signed")

    def test_batch_time_outside_ten_percent_fails(self):
        for p in (self.root / "svc" / "out").glob("*.json"):
            e = json.loads(p.read_text())
            p.write_text(json.dumps({**e, "seconds": 2 * 841.0}))  # 841 > 764 * 1.1 = 840.4
        self.assert_only_fails("batch_time")
        for p in (self.root / "svc" / "out").glob("*.json"):
            e = json.loads(p.read_text())
            p.write_text(json.dumps({**e, "seconds": 2 * 840.0}))
        self.assertEqual(self.judge()[0], 0)

    def test_uncertified_fails_unless_there_is_no_chain(self):
        p = self.root / "svc" / "out" / "002-checkpoint.json"
        p.write_text(json.dumps({**json.loads(p.read_text()), "certified": False}))
        self.assert_only_fails("certified")
        code, s = self.judge("--no-chain")
        self.assertEqual(code, 0, s)
        self.assertNotIn("certified", s["conditions"])
        self.assertIn("unavailable", s["certified"])


if __name__ == "__main__":
    unittest.main()
