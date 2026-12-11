"""Per-run hygiene (G3), shares at rest inside the member daemon (G7) and the logged seat bound
(G6), without MP-SPDZ: launch is mocked; the files a run would leave are written by hand.

* After every run command, whatever its outcome, this member's MP-SPDZ memory dumps and input
  files are overwritten and deleted; its Persistence (key shares) is left as it was.
* With "share_vault" configured, Persistence is sealed between runs: plaintext only while a run
  command is in progress; a crash's plaintext leftovers are the newer copy; scrub destroys the
  wrapped data key (H-erase).
"""

import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import test_committee_members as T  # noqa: E402

M, make_member, manifest_of = T.M, T.make_member, T.manifest_of

SHARE = "Persistence/Transactions-MSp-P0.data"
DUMPS = ("Player-Data/Input-P0-0", "Player-Data/Memory-MSp-P0", "Player-Data/Memory-B-P0-1")


class Base(unittest.TestCase):
    extra = {}

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        members = [make_member(self.dir.name, i, [1, 1, 1], 3, **self.extra) for i in range(3)]
        manifest = manifest_of(members)
        for m in members:
            m.install_manifest({"epoch": 0, "manifest": manifest})
        self.m = members[0]
        state = self.m.load(0)
        state["compiled"] = {self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        self.m.save(state)
        self.work = self.m.work(0)
        self.slot = -1

    def leave(self, rels, data=b"secret"):
        for rel in rels:
            (self.work / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.work / rel).write_bytes(data)

    def run_coin(self, during=None, refuse=False):
        self.slot += 1
        outcome = ([("", "")] * len(self.m.parties), [1] * len(self.m.parties), 0.1)

        def launch(*a, **k):
            if during:
                during()
            return outcome
        if refuse:
            state = self.m.load(0)
            state["stage"] = "keyed"  # coin needs stage installed: refused before launch
            self.m.save(state)
        with mock.patch.object(self.m, "launch", side_effect=launch):
            return self.m.run({"epoch": 0, "phase": "coin", "slot": self.slot})


class DumpScrubTest(Base):
    def test_dumps_are_gone_after_a_run_and_shares_are_untouched(self):
        self.leave(DUMPS)
        self.leave([SHARE], b"key share")
        self.leave(["Player-Data/Memory-MSp-P1"], b"another member's")
        self.run_coin()
        for rel in DUMPS:
            self.assertFalse((self.work / rel).exists(), rel)
        self.assertEqual((self.work / SHARE).read_bytes(), b"key share")
        self.assertTrue((self.work / "Player-Data/Memory-MSp-P1").exists())  # not this member's party
        self.assertTrue((self.work / "Player-Data" / "P0.pem").exists())

    def test_dumps_are_gone_after_a_refused_run(self):
        self.leave(DUMPS)
        with self.assertRaises(M.Refused):
            self.run_coin(refuse=True)
        for rel in DUMPS:
            self.assertFalse((self.work / rel).exists(), rel)

    def test_dumps_written_by_the_run_itself_are_gone(self):
        self.run_coin(during=lambda: self.leave(DUMPS))
        for rel in DUMPS:
            self.assertFalse((self.work / rel).exists(), rel)


class VaultInDaemonTest(Base):
    extra = {"share_vault": {"kms": "local", "key_file": "vault-master.key"}}

    def sealed(self):
        return sorted((self.m.epoch_dir(0) / "vault" / "files").rglob("*.enc"))

    def test_shares_are_plain_only_during_a_run(self):
        self.leave([SHARE], b"key share v1")
        seen = {}
        self.run_coin(during=lambda: seen.update(first=(self.work / SHARE).read_bytes()))
        self.assertEqual(seen["first"], b"key share v1")  # a run with no vault yet sees it as left
        self.assertFalse((self.work / SHARE).exists())
        self.assertEqual(len(self.sealed()), 1)

        def run_writes_v2():
            seen["second"] = (self.work / SHARE).read_bytes()
            (self.work / SHARE).write_bytes(b"key share v2")  # e.g. phase a stores its mask
        self.run_coin(during=run_writes_v2)
        self.assertEqual(seen["second"], b"key share v1")  # unsealed for the run
        self.assertFalse((self.work / SHARE).exists())
        self.run_coin(during=lambda: seen.update(third=(self.work / SHARE).read_bytes()))
        self.assertEqual(seen["third"], b"key share v2")  # the run's own write was sealed

    def test_a_crash_leftover_is_the_newer_copy(self):
        self.leave([SHARE], b"old")
        self.run_coin()
        self.leave([SHARE], b"newer, left by a crash")
        seen = {}
        self.run_coin(during=lambda: seen.update(v=(self.work / SHARE).read_bytes()))
        self.assertEqual(seen["v"], b"newer, left by a crash")

    def test_scrub_destroys_the_wrapped_data_key(self):
        self.leave([SHARE], b"key share")
        self.run_coin()
        reply = self.m.scrub({"epoch": 0})
        self.assertIn("data-key.wrapped", reply["vault_destroyed"])
        self.assertEqual(self.sealed(), [])
        self.assertFalse((self.m.epoch_dir(0) / "vault" / "data-key.wrapped").exists())

    def test_an_unknown_kms_is_a_config_error(self):
        cfg = T.json.loads(self.m.config_path.read_text())
        cfg["share_vault"] = {"kms": "nowhere"}
        self.m.config_path.write_text(T.json.dumps(cfg))
        with self.assertRaisesRegex(Exception, "unknown share_vault kms"):
            M.Member(self.m.config_path)


class SeatBoundTest(unittest.TestCase):
    def test_enroll_logs_the_bound_it_relies_on(self):
        with tempfile.TemporaryDirectory() as d:
            m = make_member(d, 0, [5, 3, 1, 1], 31, require_floor_guarantee=True)
            reply = m.enroll({"epoch": 0})
            bound = {"rule": "floor", "seats": 31, "validators": 4, "assigned": 30,
                     "max_corrupt_seats": 14, "guaranteed": True, "premise": "corrupt stake at most W/3"}
            self.assertEqual(reply["seat_bound"], bound)
            self.assertEqual(m.load(0)["seat_bound"], bound)

    def test_a_test_committee_without_the_guarantee_says_so(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertFalse(make_member(d, 0, [1, 1, 1], 3).enroll({"epoch": 0})["seat_bound"]["guaranteed"])


if __name__ == "__main__":
    unittest.main()
