"""Gate run 2 follow-up (proposed P2-R88): audit why a checkpoint epoch was slow, and plan the
signing window for a given S from measured attempt times."""
import json
import pathlib
import sys
import tempfile
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))

import round_audit as RA  # noqa: E402
import tower_certifier as TC  # noqa: E402

M = 64  # max_attempts pinned in member.json


def member_dir(root, name, runs, requests):
    """A member's state dir: epoch-0/ports.log with (tower epoch, window, phase) runs."""
    d = pathlib.Path(root) / name / "epoch-0"
    d.mkdir(parents=True)
    with open(d / "ports.log", "w") as fh:
        for e, k, phase in runs:
            fh.write(json.dumps({"slot": TC.slot_for(e, k, phase, M), "port_base": 0, "n": 60, "phase": phase}) + "\n")
        fh.write(json.dumps({"slot": 3, "port_base": 0, "n": 60, "phase": "keygen"}) + "\n")  # setup: ignored
    (d / "state.json").write_text(json.dumps({"epoch": 0, "stage": "keyed", "requests": requests}))
    return d.parent


class AuditTest(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()

    def audit(self, members, epoch):
        return RA.audit([member_dir(self.root, f"m{i}", runs, req) for i, (runs, req) in enumerate(members)],
                        max_attempts=M)[epoch]

    def test_pure_rejection(self):
        """Gate run 2 boundary 11000 (epoch 11 at E = 1000): every member ran a and b in the same
        windows, the last accepted."""
        runs = [(11, k, p) for k in range(4) for p in "ab"]
        req = {"tower-11": {"signed": True, "attempts": 16}}
        result = self.audit([(runs, req)] * 3, 11)
        self.assertEqual(result["verdict"], "rejection")
        self.assertEqual(result["windows"], [0, 1, 2, 3])
        self.assertEqual(result["rounds"], 4)

    def test_a_member_that_missed_a_window_is_lost_rounds(self):
        full = [(49, k, p) for k in range(3) for p in "ab"]
        missed = [(49, k, p) for k in (0, 2) for p in "ab"]
        req = {"tower-49": {"signed": True, "attempts": 12}}
        result = self.audit([(full, req), (missed, req)], 49)
        self.assertEqual(result["verdict"], "lost-rounds")
        self.assertEqual(result["desynced_windows"], [1])

    def test_a_phase_a_without_its_phase_b_is_an_abort(self):
        runs = [(77, 0, "a"), (77, 1, "a"), (77, 1, "b")]  # window 0: phase a never reached b
        req = {"tower-77": {"signed": True, "attempts": 4}}
        result = self.audit([(runs, req)] * 2, 77)
        self.assertEqual(result["verdict"], "lost-rounds")
        self.assertEqual(result["aborted_windows"], [0])

    def test_a_gap_between_windows_every_member_skipped_is_lost(self):
        runs = [(5, k, p) for k in (0, 2) for p in "ab"]
        result = self.audit([(runs, {"tower-5": {"signed": True}})] * 2, 5)
        self.assertEqual((result["verdict"], result["skipped_windows"]), ("lost-rounds", [1]))

    def test_setup_slots_are_not_signing_windows(self):
        runs = [(3, 0, "a"), (3, 0, "b")]
        d = member_dir(self.root, "m", runs, {"tower-3": {"signed": True}})
        self.assertEqual(sorted(RA.audit([d], max_attempts=M)), [3])  # the keygen slot is not an epoch

    def test_rotation_slots_are_reported_apart(self):
        runs = [(2, 0, "a"), (2, 0, "b")]
        result = self.audit([(runs, {"rotation-2": {"signed": True}})], 2)
        self.assertEqual(result["request"], "rotation-2")


class RatesTest(unittest.TestCase):
    """Pooled acceptance over runs: per signed request, rounds = attempts / S (phase a
    completions, the same on every member), the last of them accepted."""

    def test_rounds_are_pooled_over_members_and_runs(self):
        root = tempfile.mkdtemp()
        a = member_dir(root, "a", [], {"tower-1": {"signed": True, "attempts": 8},
                                       "tower-2": {"signed": True, "attempts": 4},
                                       "tower-3": {"signed": False, "attempts": 12}})
        b = member_dir(root, "b", [], {"tower-1": {"signed": True, "attempts": 8}})  # same requests
        r = RA.rates([a, b], parallel=4)
        self.assertEqual((r["accepted"], r["rounds"]), (2, 3))  # unsigned requests are not counted
        self.assertAlmostEqual(r["p_round"], 2 / 3, places=4)
        self.assertAlmostEqual(r["p_attempt"], 1 - (1 / 3) ** 0.25, places=4)
        lo, hi = r["p_round_95"]
        self.assertLess(lo, 2 / 3)
        self.assertGreater(hi, 2 / 3)


class PlanTest(unittest.TestCase):
    def test_run_2_is_reproduced(self):
        """S = 4, attempt about 718 s, B = 700 at 1.318 s: about 0.03 of epochs over 3600 s."""
        plan = RA.plan(parallel=4, attempt_s=718, block_s=1.318, phase_timeout_s=600, blocks=700)
        self.assertAlmostEqual(plan["p_round"], 0.583, places=3)
        self.assertEqual(plan["rounds_within"], 4)
        self.assertAlmostEqual(plan["p_slow_epoch"], 0.0302, places=3)
        self.assertGreater(plan["p_fail_gate"], 0.15)

    def test_the_window_is_sized_from_the_attempt_and_the_timeout(self):
        plan = RA.plan(parallel=6, attempt_s=800, block_s=1.318, phase_timeout_s=600)
        self.assertGreaterEqual(plan["blocks"] * 1.318, 800 + RA.MARGIN_S)
        self.assertLess(plan["p_fail_gate"], 0.02)

    def test_a_window_shorter_than_the_timeout_is_refused(self):
        with self.assertRaisesRegex(ValueError, "phase timeout"):
            RA.plan(parallel=4, attempt_s=300, block_s=1.0, phase_timeout_s=600, blocks=240)


def batch_member_dir(root, name, runs, requests):
    """Like member_dir, with batches (P2-R89): runs are (tower epoch, window, phase, batch)."""
    d = pathlib.Path(root) / name / "epoch-0"
    d.mkdir(parents=True)
    with open(d / "ports.log", "w") as fh:
        for e, k, phase, j in runs:
            fh.write(json.dumps({"slot": TC.slot_for(e, k, phase, M), "port_base": 0, "n": 60, "phase": phase,
                                 "batch": j}) + "\n")
    (d / "state.json").write_text(json.dumps({"epoch": 0, "stage": "keyed", "requests": requests}))
    return d.parent


class BatchesTest(unittest.TestCase):
    """Batches (proposed P2-R89): b independent S-attempt batches per window, effective S x b."""

    def test_plan_s4_by_2_is_effective_s8(self):
        one = RA.plan(parallel=8, attempt_s=718, block_s=1.318, phase_timeout_s=600, blocks=700)
        two = RA.plan(parallel=4, attempt_s=718, block_s=1.318, phase_timeout_s=600, blocks=700, batches=2)
        self.assertEqual((two["parallel"], two["batches"], two["effective_parallel"]), (4, 2, 8))
        for field in ("p_round", "rounds_within", "p_slow_epoch", "p_fail_gate", "latency_s"):
            self.assertEqual(two[field], one[field], field)
        self.assertAlmostEqual(two["p_round"], 0.826, places=3)
        self.assertNotIn("batches", RA.plan(parallel=4, attempt_s=718, block_s=1.318, phase_timeout_s=600,
                                            blocks=700))  # b = 1: today's row

    def test_a_window_shorter_than_the_batches_attempt_is_refused(self):
        """Two batches on the same hosts may take longer than one: B must still exceed the
        attempt (MemberAttempt), else the next window's start slack is missed."""
        with self.assertRaisesRegex(ValueError, "attempt"):
            RA.plan(parallel=4, attempt_s=1100, block_s=1.318, phase_timeout_s=600, blocks=700, batches=2)

    def test_rates_count_windows_and_batches(self):
        root = tempfile.mkdtemp()
        outcomes = [{"slot": 16, "accept_index": {"0": 0, "1": 0}, "batch": None},
                    {"slot": 18, "accept_index": {"0": None, "1": 1}, "batch": None},
                    {"slot": 20, "accept_index": {"0": 0, "1": 2}, "batch": 1}]
        a = batch_member_dir(root, "a", [], {"tower-1": {"signed": True, "attempts": 6, "batch_outcomes": outcomes}})
        r = RA.rates([a], parallel=1, batches=2)
        self.assertEqual((r["accepted"], r["rounds"]), (1, 3))  # windows, not attempts / (S b)
        self.assertEqual(r["per_batch"], {"0": {"accepted": 0, "rejected": 2, "aborted": 1},
                                          "1": {"accepted": 2, "rejected": 1, "aborted": 0}})
        self.assertAlmostEqual(r["p_attempt"], 1 - (1 - 1 / 3) ** 0.5, places=4)

    def test_rates_without_outcomes_use_attempts_over_s_b(self):
        root = tempfile.mkdtemp()
        a = batch_member_dir(root, "a", [], {"tower-1": {"signed": True, "attempts": 16}})
        self.assertEqual(RA.rates([a], parallel=4, batches=2)["rounds"], 2)

    def test_audit_reports_each_batch(self):
        root = tempfile.mkdtemp()
        runs = [(7, 0, p, j) for p in "ab" for j in (0, 1)] + [(7, 1, "a", 0), (7, 1, "a", 1), (7, 1, "b", 0)]
        req = {"tower-7": {"signed": True, "batch_outcomes": [
            {"slot": TC.slot_for(7, 0, "b", M), "accept_index": {"0": 0, "1": 0}, "batch": None},
            {"slot": TC.slot_for(7, 1, "b", M), "accept_index": {"0": 3}, "batch": 0}]}}
        result = RA.audit([batch_member_dir(root, "m", runs, req)], max_attempts=M)[7]
        self.assertEqual(result["verdict"], "rejection")
        # accept_index per window k: batch 0 rejected in window 0 and accepted attempt 3 in window 1
        self.assertEqual(result["batches"], {"0": {"a": [0, 1], "b": [0, 1], "accept_index": {"0": 0, "1": 3}},
                                             "1": {"a": [0, 1], "b": [0], "accept_index": {"0": 0}}})
        self.assertEqual(result["batch_without_b"], {"1": [1]})


if __name__ == "__main__":
    unittest.main()
