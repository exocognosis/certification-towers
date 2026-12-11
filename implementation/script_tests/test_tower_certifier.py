"""Plan 2 Task 9 step 1: the tower-certifier schedule, against a fake node and a fake clock."""
import json
import pathlib
import sys
import tempfile
import threading
import time
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))

import handover_driver as HD  # noqa: E402
import mldsa65_ref as R  # noqa: E402
import tower_certifier as TC  # noqa: E402

SEATS = [["A", 2], ["B", 1], ["C", 1]]
E = 10  # blocks per tower epoch
BLOCK_S = 5.0


class Clock:
    def __init__(self):
        self.now = 0.0

    def sleep(self, s):
        self.now += s


class FakeNode:
    """Height grows with the clock (one block per BLOCK_S); certified_height as the chain keeps it."""

    def __init__(self, clock, start=0):
        self.clock, self.start = clock, start
        self.certified_height, self.last_certified = 0, None

    def height(self):
        return self.start + int(self.clock.now // BLOCK_S)

    def seats_at(self, height):
        return SEATS

    def tower_status(self):
        return {"certified_height": self.certified_height, "last_certified_epoch": self.last_certified}

    def tower_keys(self):
        return {"current_key_id_hex": "k", "pending": None}


class Attempts:
    """One signing attempt per call (check, sign at S = 4, assemble, verify, submit): it takes
    `cost_s` and lands if `succeeds(epoch, n)` says so (n = attempt number for that epoch)."""

    def __init__(self, node, clock, succeeds, cost_s=10.0):
        self.node, self.clock, self.succeeds, self.cost_s = node, clock, succeeds, cost_s
        self.calls = []

    def __call__(self, epoch, committee):
        n = sum(1 for e, _, _ in self.calls if e == epoch)
        self.calls.append((epoch, committee, FakeNode.height(self.node)))  # the fake's own read never blips
        self.clock.now += self.cost_s
        if self.succeeds(epoch, n):
            self.node.certified_height, self.node.last_certified = epoch * E, epoch
            return True
        return False


class ScheduleTest(unittest.TestCase):
    def setUp(self):
        self.clock = Clock()
        self.node = FakeNode(self.clock, start=10)
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)

    def op(self, attempts):
        return TC.EpochCheckpoint(self.node, attempts, epoch_length=E, retry_s=5,
                                  poll_s=BLOCK_S, sleep=self.clock.sleep)

    def test_waits_for_h_plus_2(self):
        attempts = Attempts(self.node, self.clock, lambda e, n: True)
        self.assertIs(self.op(attempts).checkpoint(2, "k", None), True)  # h = 20, node at 10
        self.assertEqual(len(attempts.calls), 1)
        self.assertGreaterEqual(attempts.calls[0][2], 22)  # never before h + 2: block h is final then

    def test_retries_until_h_plus_E_then_skips(self):
        attempts = Attempts(self.node, self.clock, lambda e, n: False)
        self.assertEqual(self.op(attempts).checkpoint(2, "k", None), "skipped")
        self.assertGreater(len(attempts.calls), 1)  # retried
        self.assertTrue(all(h < 30 for _, _, h in attempts.calls))  # no attempt starts at or after h + E
        self.assertGreaterEqual(self.node.height(), 30)

    def test_a_late_success_inside_the_window_lands(self):
        attempts = Attempts(self.node, self.clock, lambda e, n: n == 1)
        self.assertIs(self.op(attempts).checkpoint(2, "k", None), True)
        self.assertEqual(len(attempts.calls), 2)

    def daemon(self, succeeds):
        attempts = Attempts(self.node, self.clock, succeeds)
        driver = HD.HandoverDriver(self.node, self.op(attempts), epoch_length=E, committee_seats=SEATS,
                                   committee="k", checkpoint_deadline_s=None, rotation_deadline_s=600,
                                   clock=lambda: self.clock.now, sleep=self.clock.sleep)
        metrics = pathlib.Path(self.dir.name) / "metrics.jsonl"
        return TC.TowerCertifier(self.node, driver, epoch_length=E, metrics=metrics, poll_s=BLOCK_S,
                                 sleep=self.clock.sleep), attempts, metrics

    def test_skip_is_recorded_and_next_epoch_proceeds(self):
        daemon, attempts, metrics = self.daemon(lambda e, n: e != 2)  # epoch 2 never lands
        daemon.run(first_epoch=2, last_epoch=3)
        self.assertEqual(daemon.driver.skipped, [2])
        self.assertEqual(sorted({e for e, _, _ in attempts.calls}), [2, 3])
        rows = [json.loads(line) for line in metrics.read_text().splitlines()]
        self.assertEqual([(r["epoch"], r["action"], r["skipped"]) for r in rows],
                         [(2, "checkpoint", [2]), (3, "checkpoint", [2])])
        self.assertEqual(self.node.last_certified, 3)

    def test_lag_metric_equals_height_minus_certified_height(self):
        daemon, _, metrics = self.daemon(lambda e, n: True)
        daemon.run(first_epoch=2, last_epoch=2)
        row = json.loads(metrics.read_text().splitlines()[-1])
        self.assertEqual(row["certified_height"], 20)
        self.assertEqual(row["lag_blocks"], row["height"] - row["certified_height"])
        self.assertEqual(daemon.lag_blocks(), self.node.height() - 20)

    def test_prunes_kept_votes_once_per_boundary(self):
        """Task 9 step 2: retention runs at every boundary (member prune, its own window)."""
        daemon, _, metrics = self.daemon(lambda e, n: True)
        calls = []
        daemon.prune = lambda: calls.append(self.node.height()) or {"pruned": [3]}
        daemon.run(first_epoch=2, last_epoch=3)
        self.assertEqual(len(calls), 2)
        rows = [json.loads(line) for line in metrics.read_text().splitlines()]
        self.assertEqual([r["pruned"] for r in rows], [[3], [3]])


class RestartTest(ScheduleTest):
    """Task 9 step 3: a restarted daemon checks its key against its node first (Task 8a), resumes
    after the chain's last certified epoch from its persisted shares, and never scrubs."""

    def start(self, keyed=True, check_ok=True):
        daemon, attempts, metrics = self.daemon(lambda e, n: True)
        order = []

        def self_check():
            order.append("self-check")
            if not check_ok:
                raise TC.NotServing("RECOVERY_KEY_MISMATCH: key not in force")

        daemon.scrub = lambda: order.append("scrub")
        bootstrap = lambda: order.append("keygen")
        attempts_before = len(attempts.calls)
        result = None
        try:
            result = daemon.start(self_check=self_check, keyed=lambda: keyed, bootstrap=bootstrap, last_epoch=4)
        except TC.NotServing as e:
            result = e
        return daemon, attempts, order, result, attempts_before

    def test_restart_mid_epoch_resumes_without_keygen(self):
        self.node.certified_height, self.node.last_certified = 20, 2
        daemon, attempts, order, _, _ = self.start()
        self.assertNotIn("keygen", order)
        self.assertEqual(sorted({e for e, _, _ in attempts.calls}), [3, 4])  # after the last certified

    def test_restart_runs_self_check_first(self):
        self.node.last_certified = 2
        daemon, attempts, order, _, _ = self.start()
        self.assertEqual(order[0], "self-check")
        daemon, attempts, order, result, before = self.start(check_ok=False)
        self.assertIsInstance(result, TC.NotServing)
        self.assertEqual(len(attempts.calls), before)  # nothing signed
        self.assertEqual(order, ["self-check"])

    def test_restart_never_scrubs(self):
        self.node.last_certified = 2
        _, _, order, _, _ = self.start()
        self.assertNotIn("scrub", order)
        _, _, order, _, _ = self.start(check_ok=False)  # not even when it refuses to serve
        self.assertNotIn("scrub", order)

    def test_a_late_start_begins_at_the_current_epoch(self):
        """Run 1: a daemon started long after the last certificate resumes at the current
        epoch; the ones whose window passed are recorded as skipped, never read."""
        self.node.start = 47  # epoch 4's boundary has passed; epochs 1..3 are past their window
        daemon, attempts, order, _, _ = self.start()
        self.assertEqual(sorted({e for e, _, _ in attempts.calls}), [4])
        self.assertEqual(daemon.driver.skipped[:3], [1, 2, 3])

    def test_an_error_at_a_boundary_pauses_instead_of_crashing(self):
        daemon, attempts, metrics = self.daemon(lambda e, n: True)
        calls = []

        def broken(epoch):
            calls.append(epoch)
            raise TC.MEMBER.Refused("node RPC validators: height 20 is not available")
        daemon.driver.on_boundary = broken
        daemon.run(first_epoch=2, last_epoch=3)
        rows = [json.loads(line) for line in metrics.read_text().splitlines()]
        self.assertEqual([(r["epoch"], r["action"]) for r in rows], [(2, "error"), (3, "error")])
        self.assertIn("not available", rows[0]["reason"])

    def test_node_blips_make_the_daemon_wait_not_exit(self):
        """Review: every node read outside on_boundary is retried (an RPC blip, a node restart)."""
        real, calls = self.node.height, []

        def flapping():
            calls.append(1)
            if len(calls) % 3 == 0:
                raise TC.MEMBER.Refused("node RPC status: connection refused")
            return real()
        self.node.height = flapping
        daemon, attempts, metrics = self.daemon(lambda e, n: True)
        daemon.prune = lambda: (_ for _ in ()).throw(TC.MEMBER.Refused("node RPC status: down"))
        daemon.run(first_epoch=2, last_epoch=3)
        rows = [json.loads(line) for line in metrics.read_text().splitlines()]
        self.assertEqual([r["epoch"] for r in rows], [2, 3])
        self.assertTrue(all("prune_error" in r for r in rows))
        self.assertEqual(self.node.last_certified, 3)

    def test_a_fresh_committee_keys_first_then_checks(self):
        daemon, attempts, order, _, _ = self.start(keyed=False)
        self.assertEqual(order[:2], ["keygen", "self-check"])
        self.assertEqual(sorted({e for e, _, _ in attempts.calls}), [1, 2, 3, 4])  # epoch 0 has no certificate
        rows = [json.loads(line) for line in (pathlib.Path(self.dir.name) / "metrics.jsonl").read_text().splitlines()]
        self.assertEqual([r["epoch"] for r in rows], [1, 2, 3, 4])
        self.assertEqual(daemon.driver.skipped, [])


class FakeMember:
    """member.Member's commands, scripted, as the real member behaves: per attempt `outcomes`
    holds "abort" (a party failed in phase a), "abort-b" (in phase b), "reject" (accept 0) or
    "accept"; phase a drops any pending phase a (an aborted attempt, whole-branch review);
    submit reports done. Config pins the attempt windows."""

    cfg = {"max_attempts": 8, "attempt_blocks": 10, "attempt_start_slack": 2, "phase_timeout_s": 60}

    def __init__(self, outcomes, refuse_check=False):
        self.outcomes, self.calls, self.refuse_check = list(outcomes), [], refuse_check
        self.state = {"requests": {}, "pending": None}
        self.submit_done = True

    def load(self, epoch):
        return self.state

    def check(self, req):
        self.calls.append(("check", req["request_id"], req["request"]))
        if self.refuse_check:
            raise TC.MEMBER.Refused("the node is at height 21")
        self.state["requests"].setdefault(req["request_id"], {"signed": False})

    def run(self, req):
        rid = req["request_id"]
        self.calls.append(("run", req["phase"], req["slot"], rid))
        self.timeouts = getattr(self, "timeouts", []) + [req["timeout_s"]]
        if req["phase"] == "a":
            self.state["pending"] = None
        elif (self.state["pending"] or {}).get("rid") != rid:
            raise TC.MEMBER.Refused("phase b needs the matching phase a")
        outcome = self.outcomes[0]
        if outcome == "abort" or (outcome == "abort-b" and req["phase"] == "b"):
            self.outcomes.pop(0)
            self.state["pending"] = None
            return {"parties": {"0": {"code": -9, "stdout": "", "stderr": "member: phase timed out"}}}
        reply = {"parties": {"0": {"code": 0, "stdout": "", "stderr": ""}}}
        if req["phase"] == "a":
            self.state["pending"] = {"rid": rid}
            return reply
        self.outcomes.pop(0)
        self.state["pending"] = None
        reply["accepted"] = outcome == "accept"
        if outcome == "accept":
            self.state["requests"][rid]["signed"] = True
            reply["signature"] = "aa"
        return reply

    def submit(self, req):
        self.calls.append(("submit", req["request_id"]))
        return {"outcome": "admitted" if self.submit_done else "rejected", "done": self.submit_done}


class MemberAttemptTest(unittest.TestCase):
    """Task 9 step 4b (P2-R70) with the review's fixes: one daemon's attempt with no scheduler.
    E = 10 here, so tower epoch 2 has h = 20 and attempt k's window starts at 22 + 10 k."""

    def setUp(self):
        self.h = 22

    def attempt(self, member):
        return TC.MemberAttempt(member, mpc_epoch=0, epoch_length=E, height=lambda: self.h)

    def runs(self, m):
        return [(c[1], c[2]) for c in m.calls if c[0] == "run"]

    def at(self, k, into=0):
        self.h = 22 + 10 * k + into

    def test_slots_are_the_same_on_every_member(self):
        self.assertEqual([TC.slot_for(3, k, p, max_attempts=8) for k in (0, 1) for p in "ab"],
                         [TC.SLOT_BASE + 48, TC.SLOT_BASE + 49, TC.SLOT_BASE + 50, TC.SLOT_BASE + 51])
        self.assertLess(TC.slot_for(3, 7, "b", max_attempts=8), TC.slot_for(4, 0, "a", max_attempts=8))

    def test_an_accepted_attempt_submits(self):
        m = FakeMember(["reject", "accept"])
        attempt = self.attempt(m)
        self.assertFalse(attempt(2, "k"))
        self.at(1)
        self.assertTrue(attempt(2, "k"))
        self.assertEqual(m.calls[0], ("check", "tower-2", {"type": "checkpoint", "epoch": 2, "height": 20,
                                                           "self_derived": True}))
        self.assertEqual([c[0] for c in m.calls].count("check"), 1)
        self.assertEqual(self.runs(m), [("a", TC.slot_for(2, 0, "a", 8)), ("b", TC.slot_for(2, 0, "b", 8)),
                                        ("a", TC.slot_for(2, 1, "a", 8)), ("b", TC.slot_for(2, 1, "b", 8))])
        self.assertEqual(m.calls[-1], ("submit", "tower-2"))

    def test_the_window_comes_from_the_chain_not_a_counter(self):
        """Members that disagreed on how many attempts ran still meet: k is the node's window."""
        m = FakeMember(["accept"])
        self.at(5)  # a member that ran nothing in this epoch yet
        self.assertTrue(self.attempt(m)(2, "k"))
        self.assertEqual(self.runs(m)[0], ("a", TC.slot_for(2, 5, "a", 8)))

    def test_no_attempt_starts_late_in_a_window_or_twice_in_one(self):
        m = FakeMember(["reject", "accept"])
        attempt = self.attempt(m)
        self.at(0, into=2)  # past the start slack: wait for the next window
        self.assertFalse(attempt(2, "k"))
        self.assertEqual(self.runs(m), [])
        self.at(1)
        self.assertFalse(attempt(2, "k"))  # rejected
        self.assertFalse(attempt(2, "k"))  # same window again: nothing runs
        self.assertEqual(len(self.runs(m)), 2)
        self.at(2, into=1)
        self.assertTrue(attempt(2, "k"))

    def test_the_attempt_log_records_each_decision_and_changes_nothing(self):
        """P2-R96: observe only. A missed window, an abort and an acceptance each leave a row;
        the same script without a log makes the same calls."""
        with tempfile.TemporaryDirectory() as d:
            log = pathlib.Path(d) / "m.attempts.jsonl"
            m, plain = FakeMember(["abort", "accept"]), FakeMember(["abort", "accept"])
            for member, path in ((m, log), (plain, None)):
                attempt = TC.MemberAttempt(member, mpc_epoch=0, epoch_length=E, height=lambda: self.h,
                                           log=path, clock=lambda: 100.0)
                self.at(0, into=5)
                self.assertFalse(attempt(2, "k"))  # checked, then window 0 missed
                self.assertFalse(attempt(2, "k"))  # same miss: logged once
                self.at(1)
                self.assertFalse(attempt(2, "k"))  # aborted in phase a
                self.at(2)
                self.assertTrue(attempt(2, "k"))
            self.assertEqual(m.calls, plain.calls)
            rows = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual([r["event"] for r in rows], ["checked", "missed_window", "phase", "phase", "phase"])
            self.assertEqual((rows[1]["k"], rows[1]["into"]), (0, 5))
            self.assertEqual([(r["k"], r["phase"]) for r in rows[2:]], [(1, "a"), (2, "a"), (2, "b")])
            self.assertTrue(any(c != 0 for c in rows[2]["codes"].values()))
            self.assertTrue(rows[-1]["accepted"])

    def test_an_aborted_phase_moves_to_the_next_window(self):
        m = FakeMember(["abort", "accept"])
        attempt = self.attempt(m)
        self.assertFalse(attempt(2, "k"))  # phase a failed: no phase b on that attempt
        self.at(1)
        self.assertTrue(attempt(2, "k"))
        self.assertEqual(self.runs(m), [("a", TC.slot_for(2, 0, "a", 8)), ("a", TC.slot_for(2, 1, "a", 8)),
                                        ("b", TC.slot_for(2, 1, "b", 8))])

    def test_an_aborted_phase_b_runs_a_fresh_attempt(self):
        """The real member drops the pending phase a at the abort: the next attempt runs a and b."""
        m = FakeMember(["abort-b", "accept"])
        attempt = self.attempt(m)
        self.assertFalse(attempt(2, "k"))
        self.at(1)
        self.assertTrue(attempt(2, "k"))
        self.assertEqual(self.runs(m), [("a", TC.slot_for(2, 0, "a", 8)), ("b", TC.slot_for(2, 0, "b", 8)),
                                        ("a", TC.slot_for(2, 1, "a", 8)), ("b", TC.slot_for(2, 1, "b", 8))])

    def test_a_signed_request_is_resubmitted_not_signed_again(self):
        """Review: a signed certificate whose submission failed is submitted again."""
        m = FakeMember(["accept", "accept"])
        m.submit_done = False
        attempt = self.attempt(m)
        self.assertFalse(attempt(2, "k"))  # signed, the submission rejected
        m.submit_done = True
        self.at(1)
        self.assertTrue(attempt(2, "k"))
        self.assertEqual(len(self.runs(m)), 2)  # phases a and b once only
        self.assertEqual([c[0] for c in m.calls].count("submit"), 2)

    def test_attempts_stop_at_max(self):
        m = FakeMember(["reject"] * 10)
        attempt = self.attempt(m)
        for k in range(10):
            self.at(k)
            self.assertFalse(attempt(2, "k"))
        self.assertEqual(sum(1 for c in m.calls if c[0] == "run" and c[1] == "a"), 8)

    def test_a_restarted_daemon_does_not_check_again(self):
        """Dry run (2026-11-14): a daemon restarted after its member checked tower-e must not
        check again: the node has pruned h since, so the check would refuse the whole epoch."""
        m = FakeMember(["accept"], refuse_check=True)  # a second check would be refused
        m.state["requests"]["tower-2"] = {"signed": False}
        self.assertTrue(self.attempt(m)(2, "k"))
        self.assertNotIn("check", [c[0] for c in m.calls])

    def test_a_refused_check_is_a_failed_attempt(self):
        m = FakeMember(["accept"], refuse_check=True)
        self.assertFalse(self.attempt(m)(2, "k"))
        self.assertEqual(self.runs(m), [])

    def test_another_refusal_is_a_failed_attempt(self):
        class Refusing(FakeMember):
            def run(self, req):
                raise TC.MEMBER.Refused("slot 50 reuses the previous run's ports")
        self.assertFalse(self.attempt(Refusing(["accept"]))(2, "k"))


class WindowDeadlineTest(unittest.TestCase):
    """Opt-in window deadline: a phase may run only until its attempt window ends (block_seconds
    per block), so no member is still inside attempt k when the others start k + 1. With a
    wider attempt_start_slack a late member joins the current window instead of waiting for the
    next one. E = 10 and B = 10: attempt k's window is [22 + 10 k, 32 + 10 k)."""

    def setUp(self):
        self.h = 22

    def member(self, outcomes, **cfg):
        m = FakeMember(outcomes)
        m.cfg = {**FakeMember.cfg, **cfg}
        return m

    def attempt(self, member):
        return TC.MemberAttempt(member, mpc_epoch=0, epoch_length=E, height=lambda: self.h)

    def at(self, k, into=0):
        self.h = 22 + 10 * k + into

    def test_off_by_default_the_fixed_phase_timeout_applies(self):
        m = self.member(["accept"])
        self.at(1)
        self.assertTrue(self.attempt(m)(2, "k"))
        self.assertEqual(m.timeouts, [60, 60])

    def test_on_a_phase_ends_with_its_window(self):
        m = self.member(["accept"], window_deadline=True, block_seconds=1.5)
        self.at(1)  # height 32; window 1 ends at 42: 10 blocks left
        self.assertTrue(self.attempt(m)(2, "k"))
        self.assertEqual(m.timeouts, [15, 15])

    def test_the_fixed_timeout_still_caps_the_deadline(self):
        m = self.member(["accept"], window_deadline=True, block_seconds=30)
        self.at(1)
        self.assertTrue(self.attempt(m)(2, "k"))
        self.assertEqual(m.timeouts, [60, 60])

    def test_a_wider_slack_lets_a_late_member_join_the_current_window(self):
        m = self.member(["accept"], window_deadline=True, block_seconds=1.5, attempt_start_slack=8)
        self.at(0, into=7)  # 7 blocks late: still window 0, 3 blocks (4.5 s) left
        self.assertTrue(self.attempt(m)(2, "k"))
        self.assertEqual([(c[1], c[2]) for c in m.calls if c[0] == "run"],
                         [("a", TC.slot_for(2, 0, "a", 8)), ("b", TC.slot_for(2, 0, "b", 8))])
        self.assertEqual(m.timeouts, [4, 4])

    def test_no_phase_starts_after_its_window_and_no_slot_runs_twice(self):
        m = self.member(["reject", "accept"], window_deadline=True, block_seconds=1.0, attempt_start_slack=8)
        attempt = self.attempt(m)
        self.at(0, into=7)
        self.assertFalse(attempt(2, "k"))  # rejected in window 0
        self.assertFalse(attempt(2, "k"))  # same window: nothing more runs
        self.at(0, into=10)  # window 0 is over: k = 1 starts
        self.assertTrue(attempt(2, "k"))
        slots = [c[2] for c in m.calls if c[0] == "run"]
        self.assertEqual(len(slots), len(set(slots)))

    def test_phase_b_is_not_started_once_the_window_has_ended(self):
        m = self.member(["accept"], window_deadline=True, block_seconds=1.0)
        heights = iter([32, 32, 42, 42])  # check, phase a at 32; phase b would start at 42 (window 1 over)
        attempt = TC.MemberAttempt(m, mpc_epoch=0, epoch_length=E, height=lambda: next(heights, 42))
        self.assertFalse(attempt(2, "k"))
        self.assertEqual([c[1] for c in m.calls if c[0] == "run"], ["a"])

    def test_on_needs_block_seconds(self):
        m = self.member(["accept"], window_deadline=True)
        with self.assertRaises(ValueError):
            self.attempt(m)


class WiringTest(unittest.TestCase):
    """The tower-certifier command: build_daemon wires a member to the schedule, the driver,
    the attempts, retention and the self-check gate."""

    class Member(FakeMember):
        epoch_length = E

        def __init__(self, check_ok=True, seats=SEATS):
            super().__init__(["accept"] * 8)
            self.check_ok, self.seats, self.pruned = check_ok, seats, 0
            self.node = FakeNode(Clock(), start=200)

        def load(self, epoch):
            return {"epoch": epoch, "stage": "keyed", "seat_vector": {"height": 0, "seats": SEATS},
                    "requests": {}}

        def key(self, state):
            return {"public_key": b"\x01" * 1952}

        def self_check(self, req):
            if not self.check_ok:
                raise TC.MEMBER.Refused("RECOVERY_KEY_MISMATCH: epoch 0 key ..")
            return {"serve": True}

        def prune(self, req):
            self.pruned += 1
            return {"pruned": []}

        def rpc(self, method):
            return {"sync_info": {"latest_block_height": str(self.node.height())}}

        def tower_status(self):
            return self.node.tower_status()

        def tower_keys(self):
            return {"current_key_id_hex": "", "pending": None}

        def seats_at(self, height):
            return {"seats": self.seats}

    def build(self, member):
        return TC.build_daemon(member, mpc_epoch=0, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                               retry_s=0, poll_s=0)

    def test_the_self_check_refusal_stops_the_daemon(self):
        daemon = self.build(self.Member(check_ok=False))
        with self.assertRaisesRegex(TC.NotServing, "RECOVERY_KEY_MISMATCH"):
            daemon.start_member(last_epoch=21)

    def test_a_handover_without_the_relay_pauses(self):
        m = self.Member(seats=SEATS + [["D", 1]])
        daemon = self.build(m)
        report = daemon.driver.on_boundary(20)
        self.assertEqual(report["action"], "paused")
        self.assertIn("relay", report["reason"])
        self.assertFalse(any(c[0] == "run" for c in m.calls))

    def test_the_committee_is_the_members_stored_seats_and_key(self):
        daemon = self.build(self.Member())
        self.assertEqual(daemon.driver.committee_seats, SEATS)
        self.assertEqual(daemon.driver.committee, HD.key_id(b"\x01" * 1952))
        self.assertEqual(daemon.node.height(), 200)


# ------------------------------------------------------------ relay-free handover

ADDR = ["%040X" % (0xA0 + i) for i in range(4)]
OLD_KEY, NEW_KEY = b"\x01" * 1952, b"\x02" * 1952
CHAIN = "tower-e2e-local"
TOPIC = f"{CHAIN}/handover-2"  # a seat change at h = 20 hands over with effective_epoch 2


def roster_key(i):
    return R.keygen_from_seed(bytes([i + 1]) * 32)


class ChainClock:
    """Height 22 + one block per second slept: h + 2 for the change boundary h = 20."""

    def __init__(self, start=22):
        self.now, self.start = 0.0, start

    def sleep(self, s):
        self.now += max(s, 1)

    def height(self):
        return self.start + int(self.now)


class FakeIncoming:
    """An incoming committee member (validator i of 4, one seat each) with scripted MPC runs."""

    epoch_length = E

    def __init__(self, i, root, runs=("ok", "ok"), precompiled=False, stage="new", key=NEW_KEY):
        self.index, self.parties, self.n = i, [i], 4
        self.cfg = {"chain_id": CHAIN, "validator_address": ADDR[i], "max_attempts": 8, "attempt_blocks": 10,
                    "attempt_start_slack": 2, "phase_timeout_s": 60, "precompiled": precompiled}
        self.roster_key = roster_key(i)
        self.roster_addresses = {a: roster_key(j)["public_key"] for j, a in enumerate(ADDR)}
        self.root, self.runs, self.new_key = pathlib.Path(root), list(runs), key
        self.state = {"epoch": 1, "stage": stage, "requests": {},
                      "seat_vector": {"height": 20, "seats": [[a, 1] for a in ADDR]}}
        self.calls, self.node_height = [], lambda: 22

    def epoch_dir(self, epoch):
        d = self.root / f"m{self.index}" / f"epoch-{epoch}"
        d.mkdir(parents=True, exist_ok=True)
        return d

    def load(self, epoch):
        return self.state

    def key(self, state):
        return {"public_key": self.new_key}

    def entry(self):
        return {"validator_index": self.index, "address": f"10.0.0.{self.index}", "parties": self.parties,
                "certs": {str(self.index): f"pem-{self.index}"}, "statement_sig": f"sig-{self.index}", "n": 4}

    def enroll(self, req):
        self.calls.append(("enroll", req["seats_height"]))
        if self.state["stage"] != "new":
            raise TC.MEMBER.Refused("already enrolled")
        self.state["stage"] = "enrolled"
        return self.entry()

    def install_manifest(self, req):
        self.calls.append(("install", req["manifest"]))
        self.state.update(stage="installed", manifest_sha256="m")
        return {"manifest_sha256": "m"}

    def ready(self, req):
        self.calls.append(("ready", req["phase"], req["attempt"]))
        item = {"chain_id": CHAIN, "epoch": 1, "seats_height": 20, "validator_address": ADDR[self.index],
                "phase": req["phase"], "attempt": req["attempt"], "height": self.node_height(),
                "manifest_sha256": "m", "program_hash": "h"}
        return {**item, "signature": TC.SESSION.sign_statement(self.roster_key, TC.SESSION.ready_statement(item))}

    def prepare(self, req):
        self.calls.append(("prepare", tuple(req["phases"]), bool(req.get("attestations"))))
        if self.cfg["precompiled"] and not req.get("attestations"):
            raise TC.MEMBER.Refused(f"{req['phases'][0]}: no attestations (P2-R75)")
        reply = {"programs": {p: "h" for p in req["phases"]}}
        if not self.cfg["precompiled"]:
            reply["attestations"] = {"validator_address": ADDR[self.index], "programs": {}}
        self.state.setdefault("compiled", {}).update({p: "h" for p in req["phases"]})
        return reply

    def run(self, req):
        self.calls.append(("run", req["phase"], req["slot"]))
        outcome = self.runs.pop(0)
        if outcome != "ok":
            return {"parties": {str(self.index): {"code": 1, "stdout": "", "stderr": "aborted"}}}
        reply = {"parties": {str(self.index): {"code": 0, "stdout": "", "stderr": ""}}}
        if req["phase"] == "coin":
            self.state["stage"] = "coined"
        else:
            self.state["stage"] = "keyed"
            reply["public_key"] = self.new_key.hex()
        return reply

    def authorise(self, req):
        message = TC.SESSION.incoming_authorisation(CHAIN, req["effective_epoch"], bytes.fromhex(req["new_public_key"]))
        return {"validator_address": ADDR[self.index], "effective_epoch": req["effective_epoch"],
                "new_public_key": req["new_public_key"],
                "signature": TC.SESSION.sign_statement(self.roster_key, message)}


def peer_entries(board, *indices, root=None, ready=True):
    for i in indices:
        board.put(TOPIC, f"enroll-{i}", FakeIncoming(i, root).entry())
        if ready:
            for phase in ("coin", "keygen"):
                for attempt in range(4):
                    peer_ready(board, i, phase, attempt)


def peer_ready(board, i, phase, attempt, height=22, signer=None, **change):
    item = {"chain_id": CHAIN, "epoch": 1, "seats_height": 20, "validator_address": ADDR[i], "phase": phase,
            "attempt": attempt, "height": height, "manifest_sha256": "m", "program_hash": "h", **change}
    item["signature"] = TC.SESSION.sign_statement(roster_key(i if signer is None else signer),
                                                  TC.SESSION.ready_statement(item))
    board.put(TOPIC, f"ready-{phase}-{attempt}-{ADDR[i]}", item)


class IncomingSetupTest(unittest.TestCase):
    """Relay-free keygen (P2-R70 for setup, gap 1): an incoming member enrolls itself at the
    change boundary, posts its roster-signed enroll reply on the untrusted board, builds the
    manifest from what it pulls, and, once compiled, posts a roster-signed ready item per phase
    attempt; it runs the phase at the first setup window after the latest ready item of all
    seat holders (equal manifest and program hashes), on setup slots."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.board = TC.FileBoard(pathlib.Path(self.tmp) / "board")
        self.clock = ChainClock()

    def setup(self, member, deadline_blocks=60):
        member.node_height = self.clock.height
        return TC.IncomingSetup(member, 1, self.board, self.clock.height, sleep=self.clock.sleep, poll_s=1,
                                deadline_blocks=deadline_blocks)

    def runs(self, m):
        return [(c[1], c[2]) for c in m.calls if c[0] == "run"]

    def test_a_member_keys_from_board_entries_alone(self):
        m = FakeIncoming(0, self.tmp)
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        self.assertEqual(self.setup(m).key(20), NEW_KEY)
        self.assertEqual(m.calls[0], ("enroll", 20))
        self.assertEqual(self.board.get(TOPIC)["enroll-0"]["statement_sig"], "sig-0")
        manifest = next(c[1] for c in m.calls if c[0] == "install")
        self.assertEqual(manifest, TC.SESSION.manifest(4, [FakeIncoming(i, self.tmp).entry() for i in range(4)]))
        # own ready at 22 -> the first window starting after it, 32 (w 1); keygen ready at 32 -> 42 (w 2)
        self.assertEqual(self.runs(m), [("coin", 2), ("keygen", 5)])
        self.assertTrue(all(slot < TC.SLOT_BASE for _, slot in self.runs(m)))
        self.assertIn("attest-0-coin", self.board.get(TOPIC))  # its attestations, for precompiled members
        self.assertEqual(self.board.get(TOPIC)[f"ready-coin-0-{ADDR[0]}"]["height"], 22)

    def test_install_waits_for_every_seat_on_the_board(self):
        m = FakeIncoming(0, self.tmp)
        peer_entries(self.board, 1, 2, root=self.tmp)  # validator 3 never posts
        with self.assertRaisesRegex(TC.HD.HandoverError, "cover"):
            self.setup(m).key(20)
        self.assertNotIn("install", [c[0] for c in m.calls])

    def test_the_run_waits_for_the_latest_ready_item(self):
        m = FakeIncoming(0, self.tmp)
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        peer_ready(self.board, 3, "coin", 0, height=50)  # a slow compile: ready at 50
        self.setup(m).key(20)
        self.assertEqual(self.runs(m), [("coin", 6), ("keygen", 9)])  # 52 (w 3), then 62 (w 4)

    def test_no_run_without_every_seat_holders_ready_item(self):
        m = FakeIncoming(0, self.tmp)
        peer_entries(self.board, 1, 2, 3, root=self.tmp, ready=False)
        for i in (1, 2):
            peer_ready(self.board, i, "coin", 0)
        with self.assertRaisesRegex(TC.HD.HandoverError, f"no ready item .*{ADDR[3]}"):
            self.setup(m).key(20)
        self.assertEqual(self.runs(m), [])

    def test_ready_items_that_do_not_verify_or_agree_are_not_counted(self):
        for change, pattern in (({"signer": 2}, f"no ready item .*{ADDR[3]}"),
                                ({"program_hash": "x"}, "program hash"),
                                ({"manifest_sha256": "x"}, "manifest"),
                                ({"seats_height": 30}, f"no ready item .*{ADDR[3]}"),
                                ({"epoch": 2}, f"no ready item .*{ADDR[3]}"),
                                ({"height": "99"}, f"no ready item .*{ADDR[3]}")):
            with self.subTest(change=change):
                self.setUp()
                m = FakeIncoming(0, self.tmp)
                peer_entries(self.board, 1, 2, 3, root=self.tmp)
                peer_ready(self.board, 3, "coin", 0, **change)
                with self.assertRaisesRegex(TC.HD.HandoverError, pattern):
                    self.setup(m).key(20)
                self.assertEqual(self.runs(m), [])

    def test_a_failed_keygen_retries_with_a_fresh_ready_round_without_coin(self):
        m = FakeIncoming(0, self.tmp, runs=("ok", "fail", "ok"))
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        self.assertEqual(self.setup(m).key(20), NEW_KEY)
        self.assertEqual(self.runs(m), [("coin", 2), ("keygen", 5), ("keygen", 7)])
        self.assertEqual(self.board.get(TOPIC)[f"ready-keygen-1-{ADDR[0]}"]["height"], 42)

    def test_a_restarted_member_reposts_and_does_not_enroll_again(self):
        m = FakeIncoming(0, self.tmp)
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        setup = self.setup(m)
        m.enroll({"seats_height": 20})
        setup.saved(1).write_text(json.dumps(m.entry()))  # what the first run kept
        self.assertEqual(setup.key(20), NEW_KEY)
        self.assertEqual([c[0] for c in m.calls].count("enroll"), 1)
        self.assertIn("enroll-0", self.board.get(TOPIC))

    def test_a_restarted_member_starts_a_new_ready_round(self):
        m = FakeIncoming(0, self.tmp)
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        peer_ready(self.board, 0, "coin", 0)  # posted before the restart; its run never happened
        self.setup(m).key(20)
        self.assertIn(f"ready-coin-1-{ADDR[0]}", self.board.get(TOPIC))

    def test_a_precompiled_member_takes_attestations_from_the_board(self):
        m = FakeIncoming(0, self.tmp, precompiled=True)
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        self.board.put(TOPIC, "attest-1-coin", {"validator_address": ADDR[1], "programs": {}})
        self.board.put(TOPIC, "attest-1-keygen-a-b", {"validator_address": ADDR[1], "programs": {}})
        self.assertEqual(self.setup(m).key(20), NEW_KEY)
        self.assertEqual([c for c in m.calls if c[0] == "prepare"],
                         [("prepare", ("coin",), False), ("prepare", ("coin",), True),
                          ("prepare", ("keygen", "a", "b"), False), ("prepare", ("keygen", "a", "b"), True)])

    def test_setup_gives_up_after_deadline_blocks(self):
        m = FakeIncoming(0, self.tmp, runs=("fail",) * 20)
        peer_entries(self.board, 1, 2, 3, root=self.tmp)
        with self.assertRaisesRegex(TC.HD.HandoverError, "keygen .* coin failed at window"):
            self.setup(m, deadline_blocks=None).key(20)
        self.assertEqual(self.clock.height(), 22 + 2 * E)  # 2 E by default; the driver pauses


class FakeOutgoing(FakeMember):
    """An outgoing committee member (incoming-quorum) that counts verified seats itself."""

    epoch_length = E

    def __init__(self, outcomes, index=0):
        super().__init__(outcomes)
        self.cfg = {**self.cfg, "chain_id": CHAIN, "validator_address": ADDR[index]}
        self.roster_addresses = {a: roster_key(j)["public_key"] for j, a in enumerate(ADDR)}
        self.quorum_calls = []

    def check_incoming_quorum(self, request, effective, new_key):
        self.quorum_calls.append((request["seats_height"], effective, new_key))
        if len(request["incoming_authorisations"]) * 3 <= 2 * 4:
            raise TC.MEMBER.Refused("incoming authorisations hold 2 of 4 seats; a quorum needs more than 2/3")

    def key(self, state):
        return {"public_key": OLD_KEY}


class BoardHandoverTest(unittest.TestCase):
    """The driver's handover operations with no relay: authorisations and the new key pass
    through the untrusted board; the outgoing members sign the rotation at chain windows."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.board = TC.FileBoard(pathlib.Path(self.tmp) / "board")
        self.clock = ChainClock()

    def handover(self, outgoing=None, incoming=None):
        out = None if outgoing is None else TC.MemberAttempt(outgoing, 0, E, self.clock.height)
        return TC.BoardHandover(self.board, E, self.clock.height, outgoing=outgoing, outgoing_attempt=out,
                                incoming=incoming, incoming_setup=None if incoming is None else
                                TC.IncomingSetup(incoming, 1, self.board, self.clock.height,
                                                 sleep=self.clock.sleep, poll_s=1),
                                sleep=self.clock.sleep, poll_s=1)

    def post_auths(self, *indices, key=NEW_KEY):
        for i in indices:
            auth = FakeIncoming(i, self.tmp, key=key).authorise({"effective_epoch": 2, "new_public_key": key.hex()})
            self.board.put(TOPIC, f"auth-{ADDR[i]}", auth)

    def test_an_incoming_member_posts_its_own_authorisation_and_collects_a_quorum(self):
        out, inc = FakeOutgoing(["accept"]), FakeIncoming(0, self.tmp, stage="keyed")
        self.post_auths(1, 2)
        auths = self.handover(out, inc).authorise(2, NEW_KEY, 20)
        self.assertIn(f"auth-{ADDR[0]}", self.board.get(TOPIC))
        self.assertEqual(sorted(a["validator_address"] for a in auths), ADDR[:3])
        self.assertEqual(set(auths[0]), {"validator_address", "signature"})
        self.assertEqual(out.quorum_calls[-1], (20, 2, NEW_KEY))

    def test_a_forged_board_entry_is_dropped_not_fatal(self):
        out = FakeOutgoing(["accept"])
        self.post_auths(0, 1, 2)
        forged = self.board.get(TOPIC)[f"auth-{ADDR[2]}"]
        self.board.put(TOPIC, f"auth-{ADDR[3]}", {**forged, "validator_address": ADDR[3]})  # 2's signature
        auths = self.handover(out).authorise(2, NEW_KEY, 20)
        self.assertEqual(sorted(a["validator_address"] for a in auths), ADDR[:3])

    def test_one_validators_authorisation_counts_once(self):
        self.post_auths(0, 1)
        self.board.put(TOPIC, "auth-copy", self.board.get(TOPIC)[f"auth-{ADDR[0]}"])
        with self.assertRaisesRegex(TC.HD.HandoverError, "quorum"):
            self.handover(FakeOutgoing(["accept"])).authorise(2, NEW_KEY, 20)

    def test_another_keys_quorum_does_not_authorise_this_key(self):
        self.post_auths(0, 1, 2, key=b"\x00" * 1952)
        with self.assertRaisesRegex(TC.HD.HandoverError, "quorum"):
            self.handover(FakeOutgoing(["accept"])).authorise(2, NEW_KEY, 20)

    def test_authorise_pauses_without_a_quorum_by_the_next_boundary(self):
        self.post_auths(0, 1)
        with self.assertRaisesRegex(TC.HD.HandoverError, "quorum"):
            self.handover(FakeOutgoing(["accept"])).authorise(2, NEW_KEY, 20)

    def test_a_departing_member_learns_the_key_from_a_board_quorum(self):
        self.post_auths(0, key=b"\x03" * 1952)  # a lone key without a quorum is never taken
        self.post_auths(1, 2, 3)
        self.assertEqual(self.handover(FakeOutgoing(["accept"])).keygen(20), NEW_KEY)

    def test_the_outgoing_member_signs_the_rotation_on_chain_windows(self):
        out = FakeOutgoing(["reject", "accept"])
        auths = [{"validator_address": a, "signature": "s"} for a in ADDR[:3]]
        self.handover(out).rotate(2, NEW_KEY, 20, auths)
        self.assertEqual(out.calls[0], ("check", "rotation-2", {
            "type": "rotation", "effective_epoch": 2, "new_public_key": NEW_KEY.hex(), "seats_height": 20,
            "incoming_authorisations": auths}))
        runs = [(c[1], c[2]) for c in out.calls if c[0] == "run"]
        self.assertEqual(runs, [("a", TC.slot_for(2, 0, "a", 8)), ("b", TC.slot_for(2, 0, "b", 8)),
                                ("a", TC.slot_for(2, 1, "a", 8)), ("b", TC.slot_for(2, 1, "b", 8))])
        self.assertEqual(out.calls[-1], ("submit", "rotation-2"))

    def test_rotate_pauses_at_the_next_boundary(self):
        out = FakeOutgoing(["reject"] * 10)
        with self.assertRaisesRegex(TC.HD.HandoverError, "rotation"):
            self.handover(out).rotate(2, NEW_KEY, 20, [])

    def test_resubmit_sends_a_signed_rotation_again(self):
        out = FakeOutgoing([])
        out.state["requests"]["rotation-2"] = {"signed": True}
        self.handover(out).resubmit(2, NEW_KEY, 20)
        self.assertEqual([c[0] for c in out.calls], ["submit"])

    def test_a_joiner_signs_no_rotation(self):
        inc = FakeIncoming(3, self.tmp, stage="keyed")
        self.post_auths(0, 1)
        handover = self.handover(incoming=inc)
        self.assertEqual(handover.authorise(2, NEW_KEY, 20), [])
        self.assertIn(f"auth-{ADDR[3]}", self.board.get(TOPIC))
        handover.rotate(2, NEW_KEY, 20, [])  # nothing to sign: the driver waits for the chain
        handover.resubmit(2, NEW_KEY, 20)


class RoutedCheckpointTest(unittest.TestCase):
    """After a handover the daemon certifies with the committee the driver names: its own
    incoming member's attempts, or, for a committee it is not in, it only watches the chain."""

    def test_checkpoints_go_to_the_named_committees_member(self):
        calls = []
        node = FakeNode(Clock(), start=22)
        ops = TC.RelayFreeOps(node, None, E, retry_s=0, poll_s=0, roles=[
            (HD.key_id(OLD_KEY), lambda e, c: calls.append(("old", e)) or True),
            (HD.key_id(NEW_KEY), lambda e, c: calls.append(("new", e)) or True)])
        self.assertIs(ops.checkpoint(2, HD.key_id(NEW_KEY)), True)
        self.assertTrue(ops.checkpoint(2, HD.key_id(OLD_KEY)))
        self.assertEqual(calls, [("new", 2), ("old", 2)])

    def test_a_committee_this_validator_is_not_in_is_watched(self):
        clock = Clock()
        node = FakeNode(clock, start=22)
        ops = TC.RelayFreeOps(node, None, E, retry_s=BLOCK_S, poll_s=BLOCK_S, sleep=clock.sleep, roles=[])
        node.last_certified = 2
        self.assertIs(ops.checkpoint(2, HD.key_id(NEW_KEY)), True)
        node.last_certified = 1
        self.assertEqual(ops.checkpoint(2, HD.key_id(NEW_KEY)), "skipped")


class RelayFreeWiringTest(unittest.TestCase):
    """build_daemon with a board: handover operations are wired; a restarted daemon recovers
    the handover the members' state records instead of keying or signing again."""

    class Out(WiringTest.Member):
        cfg = {**FakeMember.cfg, "chain_id": CHAIN, "validator_address": ADDR[0]}

        def __init__(self, seats=SEATS, rotation=None, check_ok=True):
            super().__init__(check_ok=check_ok, seats=seats)
            self.rotation = rotation
            self.roster_addresses = {}

        def load(self, epoch):
            state = super().load(epoch)
            if self.rotation:
                state["rotation"] = self.rotation
            return state

    def build(self, out, inc, keys=None):
        if keys is not None:
            out.tower_keys = lambda: keys
        return TC.build_daemon(out, mpc_epoch=0, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                               retry_s=0, poll_s=0, incoming=inc, incoming_epoch=1,
                               board=TC.FileBoard(pathlib.Path(tempfile.mkdtemp())))

    def test_a_board_wires_the_handover(self):
        daemon = self.build(self.Out(), None)
        self.assertIsInstance(daemon.driver.ops.handover, TC.BoardHandover)

    def test_restart_after_incoming_keygen_does_not_key_again(self):
        inc = FakeIncoming(0, tempfile.mkdtemp(), stage="keyed")
        inc.state["seat_vector"] = {"height": 20, "seats": [[a, 1] for a in ADDR]}
        daemon = self.build(self.Out(), inc)
        self.assertEqual(daemon.driver.new_key, NEW_KEY)
        self.assertIsNone(daemon.driver.submitted)

    def test_restart_after_the_rotation_check_resubmits(self):
        inc = FakeIncoming(0, tempfile.mkdtemp(), stage="keyed")
        inc.state["seat_vector"] = {"height": 20, "seats": [[a, 1] for a in ADDR]}
        daemon = self.build(self.Out(rotation={"effective_epoch": 2, "new_public_key": NEW_KEY.hex()}), inc)
        self.assertEqual(daemon.driver.submitted, NEW_KEY)

    def test_restart_after_the_handover_serves_the_new_committee(self):
        inc = FakeIncoming(0, tempfile.mkdtemp(), stage="keyed")
        inc.state["seat_vector"] = {"height": 20, "seats": [[a, 1] for a in ADDR]}
        daemon = self.build(self.Out(), inc, keys={"current_key_id_hex": "", "pending": {
            "key_id_hex": HD.key_id(NEW_KEY), "effective_epoch": 2}})
        self.assertEqual(daemon.driver.committee, HD.key_id(NEW_KEY))
        self.assertEqual(daemon.driver.committee_seats, [[a, 1] for a in ADDR])
        self.assertIsNone(daemon.driver.new_key)

    def handed_over(self):
        out = self.Out(check_ok=False)  # the old key is no longer in force: its self-check refuses
        inc = FakeIncoming(0, tempfile.mkdtemp(), stage="keyed")
        inc.state["seat_vector"] = {"height": 20, "seats": [[a, 1] for a in ADDR]}
        inc.checked, inc.pruned = [], 0
        inc.self_check = lambda req: inc.checked.append(req["epoch"]) or {"serve": True}
        inc.prune = lambda req: {"pruned": [req["epoch"]]}
        inc.rpc, inc.tower_status = out.rpc, out.tower_status  # the same node
        keys = {"current_key_id_hex": HD.key_id(NEW_KEY), "pending": None}
        inc.tower_keys = lambda: keys
        daemon = self.build(out, inc, keys=keys)
        return daemon, out, inc

    def test_a_restart_after_the_handover_self_checks_the_new_committees_member(self):
        daemon, out, inc = self.handed_over()
        daemon.run = lambda first_epoch, last_epoch: None
        daemon.start_member(last_epoch=21)  # not NotServing: A's refusal is not this daemon's committee
        self.assertEqual(inc.checked, [1])

    def test_a_keyed_joiner_is_self_checked(self):
        inc = FakeIncoming(3, tempfile.mkdtemp(), stage="keyed")
        inc.state["seat_vector"] = {"height": 20, "seats": [[a, 1] for a in ADDR]}

        def refuse(req):
            raise TC.MEMBER.Refused("RECOVERY_KEY_MISMATCH: epoch 1 key ..")
        inc.self_check, inc.tower_keys = refuse, lambda: {"current_key_id_hex": "", "pending": None}
        daemon = TC.build_daemon(None, mpc_epoch=None, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                                 retry_s=0, poll_s=0, incoming=inc, incoming_epoch=1,
                                 board=TC.FileBoard(pathlib.Path(tempfile.mkdtemp())))
        daemon.run = lambda first_epoch, last_epoch: None
        inc.rpc = lambda method: {"sync_info": {"latest_block_height": "22"}}
        inc.tower_status = lambda: {"last_certified_epoch": 1, "certified_height": 10}
        with self.assertRaisesRegex(TC.NotServing, "RECOVERY_KEY_MISMATCH"):
            daemon.start_member(last_epoch=3)

    def test_after_the_handover_the_chain_view_and_retention_follow_the_committee(self):
        daemon, out, inc = self.handed_over()
        self.assertIs(daemon.node.member, inc)
        self.assertEqual(daemon.node.mpc_epoch, 1)
        self.assertEqual(daemon.prune(), {"pruned": [1]})
        before = self.build(self.Out(), None)
        self.assertEqual((before.node.mpc_epoch, before.prune()["pruned"]), (0, []))

    def test_a_joiner_has_no_committee_until_its_handover(self):
        inc = FakeIncoming(3, tempfile.mkdtemp())
        daemon = TC.build_daemon(None, mpc_epoch=None, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                                 retry_s=0, poll_s=0, incoming=inc, incoming_epoch=1,
                                 board=TC.FileBoard(pathlib.Path(tempfile.mkdtemp())))
        self.assertIsNone(daemon.driver.committee)
        self.assertIsNone(daemon.driver.committee_seats)
        ran = []
        daemon.run = lambda first_epoch, last_epoch: ran.append(first_epoch)
        inc.rpc = lambda method: {"sync_info": {"latest_block_height": "22"}}
        inc.tower_status = lambda: {"last_certified_epoch": 1, "certified_height": 10}
        daemon.start_member(last_epoch=3)  # no shares yet: nothing to self-check, keys at its handover
        self.assertEqual(ran, [2])

    def late_joiner(self, height, readable=lambda h: True):
        """Validator 3 joins at boundary 20 (epoch 2); the chain last certified epoch 1."""
        inc = FakeIncoming(3, tempfile.mkdtemp())
        inc.rpc = lambda method: {"sync_info": {"latest_block_height": str(height)}}
        inc.tower_status = lambda: {"last_certified_epoch": 1, "certified_height": 10}

        def seats_at(h):
            if not readable(h):
                raise TC.MEMBER.Refused(f"the validators at {h} is not available on this node")
            return {"seats": [[a, 1] for a in (ADDR if h >= 20 else ADDR[:3])]}
        inc.seats_at = seats_at
        daemon = TC.build_daemon(None, mpc_epoch=None, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                                 retry_s=0, poll_s=0, incoming=inc, incoming_epoch=1,
                                 board=TC.FileBoard(pathlib.Path(tempfile.mkdtemp())))
        ran = []
        daemon.run = lambda first_epoch, last_epoch: ran.append(first_epoch)
        daemon.start_member(last_epoch=9)
        return ran

    def test_a_late_joiner_dates_its_handover_at_the_chains_change_boundary(self):
        """Gap 3: started at epoch 4, the joiner still enrolls for the change at 20 (epoch 2),
        the boundary the other daemons hand over at, not at the epoch it started in."""
        self.assertEqual(self.late_joiner(height=45), [2])

    def test_a_late_joiner_skips_boundaries_its_node_pruned(self):
        self.assertEqual(self.late_joiner(height=45, readable=lambda h: h >= 30), [3])


class PeerBoardTest(unittest.TestCase):
    """Gap 2 (board hosting): no board host. Each daemon keeps its own items and serves them
    read-only over HTTP; get() merges its own with what its peers serve. A peer can withhold or
    garble only its own items, which every reader verifies anyway (P2-R81)."""

    def board(self, peers=()):
        b = TC.PeerBoard(pathlib.Path(tempfile.mkdtemp()), peers=list(peers), timeout_s=2)
        b.serve("127.0.0.1", 0)
        self.addCleanup(b.close)
        return b

    def test_a_reader_merges_its_own_items_with_its_peers(self):
        a = self.board()
        b = self.board(peers=[a.url])
        a.put(TOPIC, "enroll-0", {"x": 0})
        b.put(TOPIC, "enroll-1", {"x": 1})
        self.assertEqual(b.get(TOPIC), {"enroll-0": {"x": 0}, "enroll-1": {"x": 1}})
        self.assertEqual(a.get(TOPIC), {"enroll-0": {"x": 0}})  # a reads only its own: no peers

    def test_an_unreachable_peer_is_skipped(self):
        b = self.board(peers=["http://127.0.0.1:9"])
        b.put(TOPIC, "enroll-1", {"x": 1})
        self.assertEqual(b.get(TOPIC), {"enroll-1": {"x": 1}})

    def test_a_peer_cannot_replace_this_members_own_items(self):
        a = self.board()
        b = self.board(peers=[a.url])
        a.put(TOPIC, "enroll-1", {"forged": True})
        b.put(TOPIC, "enroll-1", {"x": 1})
        self.assertEqual(b.get(TOPIC)["enroll-1"], {"x": 1})

    def test_garbage_from_a_peer_is_dropped(self):
        import http.server
        import threading

        class Garbage(http.server.BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                body = b'["not", "a", "dict"]' if "list" in self.path else b'{"enroll-2": 5, "ok": {"y": 1}}' + b" " * 64
                self.send_response(200)
                self.end_headers()
                self.wfile.write(body)

        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Garbage)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.shutdown)
        url = f"http://127.0.0.1:{server.server_address[1]}"
        b = self.board(peers=[url, url + "/list"])
        self.assertEqual(b.get(TOPIC), {"ok": {"y": 1}})  # non-objects dropped, a list reply ignored
        b.peers = [url]
        b.MAX_REPLY = 40  # the reply is 95 bytes, its JSON 31: a cut at 41 still parses, yet is withheld
        self.assertEqual(b.get(TOPIC), {})

    def test_the_command_line_picks_the_board(self):
        d = tempfile.mkdtemp()
        self.assertIsNone(TC.make_board(None))
        self.assertIs(type(TC.make_board(d)), TC.FileBoard)
        b = TC.make_board(d, "127.0.0.1:0", "http://127.0.0.1:9,")
        self.addCleanup(b.close)
        self.assertIsInstance(b, TC.PeerBoard)
        self.assertEqual(b.peers, ["http://127.0.0.1:9"])
        with self.assertRaises(SystemExit):
            TC.make_board(None, "127.0.0.1:0")

    def test_the_server_refuses_paths_outside_its_topics(self):
        import urllib.error
        import urllib.request
        a = self.board()
        a.put(TOPIC, "enroll-0", {"x": 0})
        for path in ("/../etc", "/a/../../b", "/%2e%2e/x"):
            with self.subTest(path=path), self.assertRaises(urllib.error.HTTPError):
                urllib.request.urlopen(a.url + path, timeout=2)
        with urllib.request.urlopen(f"{a.url}/{TOPIC}", timeout=2) as reply:
            self.assertEqual(json.loads(reply.read()), {"enroll-0": {"x": 0}})


class PrepareLockTest(unittest.TestCase):
    """Daemons sharing one host (dev and tests): a file lock makes their compiles take turns
    across processes (a phase a compile peaks near 4 GB); the default is no lock."""

    def test_holders_of_one_lock_file_take_turns(self):
        import threading
        path = pathlib.Path(tempfile.mkdtemp()) / "prepare.lock"
        import time
        inside, overlap, done = [], [], []

        def hold(i):
            with TC.FileLock(path):
                inside.append(i)
                if len(inside) > 1:
                    overlap.append(list(inside))
                time.sleep(0.05)
                inside.remove(i)
            done.append(i)

        threads = [threading.Thread(target=hold, args=(i,)) for i in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual((overlap, sorted(done)), ([], [0, 1, 2, 3]))

    def test_the_command_line_lock_is_optional(self):
        self.assertIsNone(TC.make_prepare_lock(None))
        self.assertIsInstance(TC.make_prepare_lock("/tmp/x.lock"), TC.FileLock)


class CommandLineTest(unittest.TestCase):
    """How long a daemon waits for its handover's rotation to show on chain is configurable:
    an outgoing committee's signing can take many windows (ML-DSA rejection sampling)."""

    def test_the_rotation_deadline_is_a_flag(self):
        base = ["--metrics", "m.jsonl", "--config", "c.json"]
        self.assertEqual(TC.parser().parse_args(base).rotation_deadline_s, 3600)
        self.assertEqual(TC.parser().parse_args(base + ["--rotation-deadline-s", "14400"]).rotation_deadline_s,
                         14400)


class DepartedRestartTest(unittest.TestCase):
    """Gap 5: a departing validator's daemon (no incoming member) restarted after its handover
    recovers it from its outgoing member's rotation record: the chain shows that key, so the
    committee is the new one (watched), seated as the chain says at the change boundary."""

    def build(self, keys, rotation):
        out = RelayFreeWiringTest.Out(rotation=rotation)
        out.tower_keys = lambda: keys
        out.seats_at = lambda height: {"seats": [[a, 1] for a in (ADDR[:3] if height >= 20 else ADDR)]}
        return TC.build_daemon(out, mpc_epoch=0, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                               retry_s=0, poll_s=0, board=TC.FileBoard(pathlib.Path(tempfile.mkdtemp())))

    def test_a_departed_daemon_restarts_watching_the_new_committee(self):
        daemon = self.build({"current_key_id_hex": HD.key_id(NEW_KEY), "pending": None},
                            {"effective_epoch": 2, "new_public_key": NEW_KEY.hex()})
        self.assertEqual(daemon.driver.committee, HD.key_id(NEW_KEY))
        self.assertEqual(daemon.driver.committee_seats, [[a, 1] for a in ADDR[:3]])

    def test_before_the_chain_shows_it_the_rotation_is_resubmitted(self):
        daemon = self.build({"current_key_id_hex": HD.key_id(OLD_KEY), "pending": None},
                            {"effective_epoch": 2, "new_public_key": NEW_KEY.hex()})
        self.assertEqual(daemon.driver.committee, HD.key_id(OLD_KEY))
        self.assertEqual((daemon.driver.new_key, daemon.driver.submitted), (NEW_KEY, NEW_KEY))


class RetireTest(unittest.TestCase):
    """Gap 4: once its node shows the new key in force, the outgoing member scrubs its old key
    shares (member scrub when new_key_in_force, P2-R63), departing or staying; until then the
    member refuses and nothing is deleted; it is asked once per boundary and never again after."""

    def build(self, out):
        return TC.build_daemon(out, mpc_epoch=0, metrics=pathlib.Path(tempfile.mkdtemp()) / "m.jsonl",
                               retry_s=0, poll_s=0, board=TC.FileBoard(pathlib.Path(tempfile.mkdtemp())))

    class Out(WiringTest.Member):
        cfg = {**FakeMember.cfg, "chain_id": CHAIN, "validator_address": ADDR[0]}
        roster_addresses = {}

        def __init__(self, in_force):
            super().__init__()
            self.in_force, self.scrubs, self.stage = in_force, [], "keyed"

        def load(self, epoch):
            return {**super().load(epoch), "stage": self.stage, "rotation_signed": True}

        def scrub(self, req):
            self.scrubs.append(req)
            if not self.in_force:
                raise TC.MEMBER.Refused("the new key 02.. is not in force on this node")
            self.stage = "scrubbed"
            return {"scrubbed": ["Persistence/Transactions-P0.data"]}

    def test_the_old_shares_go_once_the_new_key_is_in_force(self):
        out = self.Out(in_force=False)
        daemon = self.build(out)
        self.assertIsNone(daemon.retire())  # refused: kept
        out.in_force = True
        self.assertEqual(daemon.retire(), ["Persistence/Transactions-P0.data"])
        self.assertEqual(out.scrubs[-1], {"epoch": 0, "when": "new_key_in_force"})
        self.assertIsNone(daemon.retire())  # scrubbed already: not asked again
        self.assertEqual(len(out.scrubs), 2)

    def test_no_scrub_before_a_signed_rotation(self):
        out = self.Out(in_force=True)
        out.load = lambda epoch: {**WiringTest.Member.load(out, epoch), "stage": "keyed"}
        self.assertIsNone(self.build(out).retire())
        self.assertEqual(out.scrubs, [])

    def test_every_boundary_row_records_it(self):
        out = self.Out(in_force=True)
        daemon = self.build(out)
        daemon.driver.on_boundary = lambda epoch: {"epoch": epoch, "action": "checkpoint"}
        daemon.run(first_epoch=19, last_epoch=19)  # h + 2 = 192, below the node at 200
        row = json.loads(daemon.metrics.read_text().splitlines()[-1])
        self.assertEqual(row["retired"], ["Persistence/Transactions-P0.data"])


sys.path.insert(0, str(REPO / "script_tests"))
import test_committee_members as TCM  # noqa: E402


@unittest.skipUnless(TCM.CLI.exists(), f"{TCM.CLI} not built (cargo build --all-features --bins)")
class BoundaryCaptureTest(TCM.DytallixMember, unittest.TestCase):
    """The scheduling gap (paper, "What remains unproven"): a member whose attempt for epoch
    e - 1 overruns boundary h = e E read h's data (validators at h, blocks h..h+2) only when its
    attempt loop got to e, by which time a pruning node had dropped it. Each member now keeps
    the boundary as soon as it is final, from a watch independent of the attempts, and checks
    e from what it kept. A real member on the h3 fixture (E = 3, epoch 1 at h = 3); MPC runs
    are scripted (no MP-SPDZ here)."""

    NAME, HEIGHT, EPOCH_LENGTH = "h3", 3, 3

    def setUp(self):
        super().setUp()
        self.m.cfg.update(attempt_blocks=1, attempt_start_slack=1)  # a window per block
        self.release, self.running, self.runs = threading.Event(), threading.Event(), []
        state = self.m.load(0)  # epoch 0's request: checked earlier (as after a restart)
        state["requests"] = {"prev": {"type": "checkpoint", "height": 0, "signed": False}}
        self.m.save(state)
        self.m.run, self.m.submit = self.scripted_run, lambda req: {"done": True}
        self.watch = None

    def tearDown(self):
        self.release.set()
        if self.watch is not None:
            self.watch.stop()
        super().tearDown()

    def scripted_run(self, req):
        """member.run's state handling: it loads state, runs the MPC (here: waits while the
        previous epoch's attempt overruns), then saves the state it loaded."""
        state = self.m.load(0)
        self.runs.append((req["request_id"], req["phase"]))
        if req["request_id"] == "prev":
            self.running.set()
            self.assertTrue(self.release.wait(30))
            self.m.save(state)  # stale: anything written to state.json meanwhile is lost
            return {"parties": {"0": {"code": -9, "stdout": "", "stderr": "member: phase timed out"}}}
        if req["phase"] == "b":
            state["requests"][req["request_id"]]["signed"] = True
        self.m.save(state)
        return {"parties": {"0": {"code": 0, "stdout": "", "stderr": ""}}, "accepted": True}

    def prune_node(self):
        """The node drops h..h+2 (a pruning horizon behind the head): what it now answers."""
        for h in range(self.HEIGHT, self.HEIGHT + 3):
            del self.node.files[("block", h)]
        self.node.validators = self.node.next_validators = None

    def test_a_boundary_kept_during_an_overrunning_attempt_is_signed_after_the_node_pruned_it(self):
        daemon = TC.build_daemon(self.m, 0, pathlib.Path(self.dir.name) / "m.jsonl", retry_s=0, poll_s=0.01)
        # the previous epoch's attempt: window k = 3 at head h + 2 = 5, its MPC still running
        prev = threading.Thread(target=TC.MemberAttempt(self.m, 0, self.EPOCH_LENGTH, lambda: self.node.latest).sign,
                                args=(0, "prev", None))
        prev.start()
        self.assertTrue(self.running.wait(30))
        # the daemon's watch runs on its own while that attempt holds the daemon's loop
        self.watch = daemon.watch.start()
        kept = self.m.epoch_dir(0) / "boundaries" / f"height-{self.HEIGHT}"
        for _ in range(3000):
            if kept.is_dir():
                break
            time.sleep(0.01)
        self.assertTrue(kept.is_dir(), "boundary h not kept while the previous attempt runs")
        self.watch.stop()
        self.prune_node()
        self.release.set()
        prev.join(30)
        self.assertFalse(prev.is_alive())
        self.assertIsNotNone(self.m.captured(0, self.HEIGHT))  # the overrun's stale save kept it
        # the node no longer serves h..h+2; the daemon's boundary 1 (the driver's seats at h,
        # then the checkpoint's check) runs from the kept data, and epoch 1 is signed
        with self.assertRaises(TC.MEMBER.Refused):
            self.m.rpc_raw("block", height=self.HEIGHT)
        daemon.run(first_epoch=1, last_epoch=1)
        row = json.loads(daemon.metrics.read_text().splitlines()[-1])
        self.assertEqual((row["epoch"], row["action"], row["skipped"]), (1, "checkpoint", []))
        request = self.m.load(0)["requests"]["tower-1"]
        self.assertEqual(request["message"], self.expected["message"])
        self.assertTrue(request["signed"])
        self.assertEqual(self.runs[-2:], [("tower-1", "a"), ("tower-1", "b")])

    def test_kept_boundaries_go_once_certified_or_past_their_window(self):
        attempt = TC.MemberAttempt(self.m, 0, self.EPOCH_LENGTH, lambda: self.node.latest)
        self.assertTrue(attempt.capture(1))
        self.assertFalse(attempt.capture(1))  # kept once: no second read
        kept = self.m.epoch_dir(0) / "boundaries" / f"height-{self.HEIGHT}"
        self.assertEqual(self.m.prune({"epoch": 0})["captures"], [])  # still signable: kept
        self.node.latest = self.HEIGHT + self.EPOCH_LENGTH  # h + E: the daemon skips epoch 1
        self.assertEqual(self.m.prune({"epoch": 0})["captures"], [self.HEIGHT])
        self.assertFalse(kept.exists())
        # nor is it read again: the watch keeps only the current boundary
        watch = TC.BoundaryWatch(TC.ServingChain(lambda: (self.m, 0)), [attempt], self.EPOCH_LENGTH)
        self.assertEqual(watch.poll_once(), [])
        self.assertFalse(kept.exists())

    def test_the_daemon_watches_with_every_role_member(self):
        daemon = TC.build_daemon(self.m, 0, pathlib.Path(self.dir.name) / "m.jsonl", poll_s=0.01)
        self.assertEqual(daemon.watch.poll_once(), [1])
        self.assertIsNotNone(self.m.captured(0, self.HEIGHT))
        self.assertIsNone(daemon.watch.thread)  # main starts it; build_daemon does not

    def test_a_boundary_is_not_kept_before_h_plus_2(self):
        self.node.latest = self.HEIGHT + 1
        with self.assertRaisesRegex(TC.MEMBER.Refused, r"h\+2"):
            self.m.capture({"epoch": 0, "height": self.HEIGHT})
        self.assertFalse((self.m.epoch_dir(0) / "boundaries" / f"height-{self.HEIGHT}").exists())


if __name__ == "__main__":
    unittest.main()
