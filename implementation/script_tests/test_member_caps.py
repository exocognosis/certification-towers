"""Member-side caps and the bad-seed restart (member.py), without MP-SPDZ.

* Attempt cap kappa_max (paper: Thm. rej / Cor. batch need A_all <= kappa_max Q_S whatever the
  coordinator does): a budget per message representative mu, read from the member's own config,
  charged durably *before* the parties launch, shared by every request with that mu and kept
  across re-checks; phase a is refused once a batch would exceed it.
* Key-setup run cap R_key (Prop. keybias): every coin is a run, counted durably before launch;
  a failed keygen or a bad seed discards the run and needs a fresh coin; past R_key the member
  refuses.
* Bad-seed restart (Remark badseeds): after coin opens rho, the member computes the rank defect
  d(rho) of ExpandA(rho) over the NTT slots and refuses keygen unless d = 0.
"""

import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from test_committee_members import M, R, make_member, manifest_of  # noqa: E402

FAILED = ([("", "")] * 1, [1], 0.1)


def launched(member, out="", code=0):
    return ([(out, "")] * len(member.parties), [code] * len(member.parties), 0.1)


def coin_stdout(rho):
    bits = [(rho[i] >> j) & 1 for i in range(32) for j in range(8)]
    return f"coin_bits [{', '.join(map(str, bits))}]\n"


class Base(unittest.TestCase):
    extra = {}

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        members = [make_member(self.dir.name, i, [1, 1, 1], 3, **self.extra) for i in range(3)]
        manifest = manifest_of(members)
        for m in members:
            m.install_manifest({"epoch": 0, "manifest": manifest})
        self.m = members[0]
        state = self.m.load(0)
        state["compiled"] = {self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        self.m.save(state)
        self.slot = -1

    def tearDown(self):
        self.dir.cleanup()

    def run_job(self, phase, outcome=None, **extra):
        self.slot += 1
        with mock.patch.object(self.m, "launch", return_value=outcome or launched(self.m, code=1)) as launch:
            reply = self.m.run({"epoch": 0, "phase": phase, "slot": self.slot, **extra})
        return reply, launch

    def set_state(self, **fields):
        state = self.m.load(0)
        state.update(fields)
        self.m.save(state)


class AttemptCapTest(Base):
    extra = {"kappa_max": 2}

    def keyed(self, **requests):
        request = {"type": "checkpoint", "height": 5, "message": "", "mu": "11" * 64, "signed": False}
        self.set_state(stage="keyed", requests={rid: {**request, **r} for rid, r in requests.items()})

    def test_phase_a_is_refused_once_the_budget_is_spent_even_by_aborted_attempts(self):
        self.keyed(r1={})
        for _ in range(2):
            self.run_job("a", request_id="r1")  # each launch fails: an aborted attempt still counts
        with self.assertRaisesRegex(M.Refused, "attempt cap"):
            self.run_job("a", request_id="r1")
        self.assertEqual(self.m.load(0)["budget"]["11" * 64]["attempts_used"], 2)

    def test_the_budget_is_charged_on_disk_before_the_parties_launch(self):
        self.keyed(r1={})
        seen = []

        def launch(*args, **kwargs):
            seen.append(self.m.load(0)["budget"]["11" * 64]["attempts_used"])
            return launched(self.m, code=1)
        self.slot += 1
        with mock.patch.object(self.m, "launch", side_effect=launch):
            self.m.run({"epoch": 0, "phase": "a", "slot": self.slot, "request_id": "r1"})
        self.assertEqual(seen, [1])

    def test_requests_with_one_mu_share_one_budget(self):
        self.keyed(r1={}, r2={"height": 6})
        self.run_job("a", request_id="r1")
        self.run_job("a", request_id="r2")
        with self.assertRaisesRegex(M.Refused, "attempt cap"):
            self.run_job("a", request_id="r1")

    def test_a_recheck_keeps_the_budget(self):
        """store_check rewrites the request record; the budget is keyed by mu and survives."""
        self.keyed(r1={})
        self.run_job("a", request_id="r1")
        state = self.m.load(0)
        key = {"tr": bytes(64)}
        with mock.patch.object(M.R, "message_representative", return_value=bytes.fromhex("11" * 64)):
            self.m.store_check(state, key, "r1", "checkpoint", {"height": 5}, 5, b"m", {})
        self.run_job("a", request_id="r1")
        with self.assertRaisesRegex(M.Refused, "attempt cap"):
            self.run_job("a", request_id="r1")

    def test_a_refused_phase_a_launches_nothing(self):
        self.keyed(r1={})
        self.set_state(budget={"11" * 64: {"attempts_used": 2}})
        self.slot += 1
        with mock.patch.object(self.m, "launch") as launch:
            with self.assertRaisesRegex(M.Refused, "attempt cap"):
                self.m.run({"epoch": 0, "phase": "a", "slot": self.slot, "request_id": "r1"})
        launch.assert_not_called()


class ParallelAttemptCapTest(Base):
    extra = {"kappa_max": 6, "parallel": 4}

    def test_a_batch_that_would_cross_the_cap_is_refused(self):
        request = {"type": "checkpoint", "height": 5, "message": "", "mu": "22" * 64, "signed": False}
        self.set_state(stage="keyed", requests={"r1": request})
        self.run_job("a", request_id="r1")
        with self.assertRaisesRegex(M.Refused, r"attempt cap.*4 \+ 4 > 6"):
            self.run_job("a", request_id="r1")


class BatchedWindowCapTest(Base):
    """A window launches batches x parallel attempts (P2-R89); all are charged at launch."""
    extra = {"kappa_max": 12, "parallel": 4, "batches": 2}

    def run_batched(self):
        self.slot += 1
        with mock.patch.object(self.m, "check_key_copies"), \
                mock.patch.object(self.m, "launch_batches", return_value=[]):
            try:
                self.m.run({"epoch": 0, "phase": "a", "slot": self.slot, "request_id": "r1"})
            except M.Refused as e:
                if "attempt cap" in str(e):
                    raise
            except Exception:
                pass  # what happens after the launch is not under test

    def test_the_whole_window_is_charged(self):
        self.assertEqual(self.m.attempts_per_window, 8)
        request = {"type": "checkpoint", "height": 5, "message": "", "mu": "33" * 64, "signed": False}
        self.set_state(stage="keyed", requests={"r1": request})
        self.run_batched()
        self.assertEqual(self.m.load(0)["budget"]["33" * 64]["attempts_used"], 8)
        with self.assertRaisesRegex(M.Refused, r"attempt cap.*8 \+ 8 > 12"):
            self.run_batched()


class CapConfigTest(unittest.TestCase):
    def test_defaults_and_invalid_values(self):
        with tempfile.TemporaryDirectory() as d:
            m = make_member(d, 0, [1, 1, 1], 3)
            self.assertEqual((m.kappa_max, m.r_key), (M.DEFAULT_KAPPA_MAX, M.DEFAULT_R_KEY))
        for bad in ({"kappa_max": 0}, {"r_key": 0}, {"kappa_max": "512"}, {"kappa_max": 3, "parallel": 4},
                    {"kappa_max": 7, "parallel": 4, "batches": 2}):
            with tempfile.TemporaryDirectory() as d, self.assertRaises(ValueError):
                make_member(d, 0, [1, 1, 1], 3, **bad)


class RankDefectTest(unittest.TestCase):
    def test_a_random_seed_has_no_defect(self):
        self.assertEqual(M.rank_defect(bytes(range(32))), 0)

    def test_degenerate_matrices(self):
        zero = [[[0] * R.N for _ in range(R.L)] for _ in range(R.K)]
        self.assertEqual(M.rank_defect_of(zero), R.L * R.N)
        # one slot where every row is the same: rank 1 there, so every 5-row block loses 4
        a = R.expand_a(bytes(range(32)))
        for r in range(R.K):
            for s in range(R.L):
                a[r][s][7] = a[0][s][7]
        self.assertEqual(M.rank_defect_of(a), R.L - 1)

    def test_rank_mod_q(self):
        self.assertEqual(M.rank_mod_q([[1, 2], [2, 4]]), 1)
        self.assertEqual(M.rank_mod_q([[1, 0], [0, R.Q + 1]]), 2)


class KeySetupCapTest(Base):
    extra = {"r_key": 3}
    RHO = bytes(range(32))

    def coin(self, defect=0, code=0):
        with mock.patch.object(M, "rank_defect", return_value=defect):
            return self.run_job("coin", launched(self.m, coin_stdout(self.RHO), code))

    def test_a_good_seed_is_coined(self):
        reply, _ = self.coin()
        state = self.m.load(0)
        self.assertEqual((state["stage"], state["rho"]), ("coined", self.RHO.hex()))
        self.assertEqual(state["key_setup"]["runs_used"], 1)
        self.assertEqual(reply["rank_defect"], 0)

    def test_a_bad_seed_is_discarded_and_needs_a_fresh_coin(self):
        reply, _ = self.coin(defect=4)
        self.assertTrue(reply["bad_seed"])
        state = self.m.load(0)
        self.assertEqual(state["stage"], "installed")
        self.assertNotIn("rho", state)
        self.assertEqual(state["key_setup"]["discarded"], [{"run": 1, "reason": "bad_seed", "rank_defect": 4,
                                                            "rho": self.RHO.hex()}])
        # keygen, a and b are compiled with A: the bad seed's programs are dropped
        self.assertEqual(set(state["compiled"]), {self.m.name("coin")[0]})
        with self.assertRaisesRegex(M.Refused, "keygen.*(not compiled here)|keygen needs stage coined"):
            self.run_job("keygen")
        self.coin()  # a fresh coin is allowed, and counts
        self.assertEqual(self.m.load(0)["key_setup"]["runs_used"], 2)

    def test_runs_are_counted_on_disk_before_launch_and_capped(self):
        seen = []

        def launch(*args, **kwargs):
            seen.append(self.m.load(0)["key_setup"]["runs_used"])
            return launched(self.m, code=1)  # the coin aborts: still a run
        for _ in range(3):
            self.slot += 1
            with mock.patch.object(self.m, "launch", side_effect=launch):
                self.m.run({"epoch": 0, "phase": "coin", "slot": self.slot})
        self.assertEqual(seen, [1, 2, 3])
        self.slot += 1
        with mock.patch.object(self.m, "launch") as launch_mock:
            with self.assertRaisesRegex(M.Refused, "key-setup run cap"):
                self.m.run({"epoch": 0, "phase": "coin", "slot": self.slot})
        launch_mock.assert_not_called()
        self.assertEqual(self.m.load(0)["key_setup"]["outcome"], "exhausted")

    def test_bad_seeds_count_towards_the_cap(self):
        for _ in range(3):
            self.coin(defect=1)
        with self.assertRaisesRegex(M.Refused, "key-setup run cap"):
            self.coin()

    def test_a_failed_keygen_discards_the_run(self):
        self.coin()
        self.run_job("keygen")  # the launch fails
        state = self.m.load(0)
        self.assertEqual(state["stage"], "installed")
        self.assertNotIn("rho", state)
        self.assertEqual(state["key_setup"]["discarded"][-1]["reason"], "keygen_failed")
        with self.assertRaisesRegex(M.Refused, "keygen.*(not compiled here)|keygen needs stage coined"):
            self.run_job("keygen")

    def test_a_completed_keygen_adopts_the_key(self):
        key = R.keygen_from_seed(bytes(32))
        self.RHO = key["rho"]
        self.coin()
        t = [(key["t1"][i][j] * (1 << R.D) + key["t0"][i][j]) % R.Q for i in range(R.K) for j in range(R.N)]
        reply, _ = self.run_job("keygen", launched(self.m, f"keygen_t [{', '.join(map(str, t))}]\n"))
        state = self.m.load(0)
        self.assertEqual((state["stage"], state["key_setup"]["outcome"]), ("keyed", "adopted"))
        self.assertEqual(reply["public_key"], key["public_key"].hex())


class DealtKeyCheckTest(unittest.TestCase):
    def test_a_dealt_key_with_a_defect_is_refused(self):
        with mock.patch.object(M, "rank_defect", return_value=2):
            with self.assertRaisesRegex(M.Refused, "rank defect 2"):
                M.check_dealt_seed(bytes(32))
        with mock.patch.object(M, "rank_defect", return_value=0):
            self.assertEqual(M.check_dealt_seed(bytes(32)), 0)


if __name__ == "__main__":
    unittest.main()
