"""Plan 2 Task 7 step 5: the handover driver (P2-R68), against a fake chain and a fake MPC."""
import hashlib
import pathlib
import sys
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))

import handover_driver as HD  # noqa: E402

OLD = [["A", 2], ["B", 1], ["C", 1]]
NEW = [["A", 2], ["B", 1], ["C", 1], ["D", 1]]  # a validator joins


def key_id(key):
    return hashlib.sha3_256(key).hexdigest()


class FakeChain:
    def __init__(self, seats_by_epoch, last_certified, old_key, epoch_length=10):
        self.seats_by_epoch, self.length = seats_by_epoch, epoch_length
        self.last_certified, self.current, self.pending = last_certified, key_id(old_key), None
        self.lands = True  # whether a submitted rotation shows up as pending

    head = 0  # node height: epochs whose window (e + 1) * E has passed are skipped unread

    def seats_at(self, height):
        if height < self.pruned_below:
            raise RuntimeError(f"height {height} is not available, lowest height is {self.pruned_below}")
        return self.seats_by_epoch(height // self.length)

    pruned_below = 0

    def height(self):
        return self.head

    def tower_status(self):
        return {"last_certified_epoch": self.last_certified}

    def tower_keys(self):
        return {"current_key_id_hex": self.current,
                "pending": None if self.pending is None else {"key_id_hex": self.pending[0],
                                                              "effective_epoch": self.pending[1]}}


class FakeOps:
    """Records every call as (name, args, start, end) on a fake clock; each call takes 1 s."""

    def __init__(self, chain, clock):
        self.chain, self.clock, self.calls = chain, clock, []
        self.keygen_fails = False
        self.new_key = b"\x07" * 1952
        self.fail_checkpoint = {}  # epoch -> number of times it fails (False), or "raise"
        self.signed = set()  # keys the outgoing members signed a rotation to

    def record(self, name, *args):
        start = self.clock.now
        self.clock.now += 1
        self.calls.append((name, args, start, self.clock.now))

    def checkpoint(self, epoch, committee, deadline):
        self.record("checkpoint", epoch, committee)
        fail = self.fail_checkpoint.get(epoch)
        if fail == "raise":
            del self.fail_checkpoint[epoch]
            raise RuntimeError("member refused: stale seats")
        if fail == "skip":
            return "skipped"
        if fail:
            self.fail_checkpoint[epoch] -= 1
            return False
        self.chain.last_certified = epoch
        return True

    def keygen(self, height):
        self.record("keygen", height)
        if self.keygen_fails:
            raise HD.HandoverError("keygen aborted")
        return self.new_key

    def authorise(self, effective, new_key, height):
        self.record("authorise", effective, height)
        return [{"validator_address": "A", "signature": "00"}]

    def rotate(self, effective, new_key, height, auths):
        self.record("rotate", effective, height)
        if new_key in self.signed:  # as member.check_rotation: one rotation per outgoing key
            raise HD.HandoverError("this key has already signed its rotation")
        self.signed.add(new_key)
        if self.chain.lands:
            self.chain.pending = (key_id(new_key), effective)
        return {"submitted": True}

    def resubmit(self, effective, new_key, height):
        self.record("resubmit", effective, height)
        if self.chain.lands:
            self.chain.pending = (key_id(new_key), effective)


class Clock:
    def __init__(self):
        self.now = 0.0

    def sleep(self, s):
        self.now += s


class DriverTest(unittest.TestCase):
    def setUp(self):
        self.clock = Clock()
        self.change_at = 5
        self.chain = FakeChain(lambda e: NEW if e >= self.change_at else OLD, 3, b"\x01" * 1952)
        self.ops = FakeOps(self.chain, self.clock)
        self.new_id = key_id(self.ops.new_key)
        self.driver = HD.HandoverDriver(self.chain, self.ops, epoch_length=10, committee_seats=OLD,
                                        committee="old", checkpoint_deadline_s=600,
                                        rotation_deadline_s=300, poll_s=60,
                                        clock=lambda: self.clock.now, sleep=self.clock.sleep)

    def names(self):
        return [(c[0], c[1][0]) for c in self.ops.calls]

    def test_unchanged_seats_only_certify(self):
        report = self.driver.on_boundary(4)
        self.assertEqual(self.names(), [("checkpoint", 4)])
        self.assertEqual((report["action"], report["lag_epochs"]), ("checkpoint", 0))

    def test_handover_sequence_never_overlaps_signing(self):
        self.driver.on_boundary(4)
        report = self.driver.on_boundary(5)
        self.assertEqual(self.names(), [("checkpoint", 4), ("keygen", 50), ("authorise", 5), ("rotate", 5),
                                        ("checkpoint", 5)])
        spans = [(c[2], c[3]) for c in self.ops.calls]
        for (s1, e1), (s2, _) in zip(spans, spans[1:]):
            self.assertLessEqual(e1, s2, "two calls overlap")
        # the old committee never signs epoch 5; the new one does, after the rotation landed
        self.assertEqual(self.ops.calls[-1][1], (5, self.new_id))
        self.assertEqual(report["action"], "handover")
        self.assertEqual(self.driver.committee_seats, NEW)

    def test_effective_epoch_is_the_change_epoch(self):
        self.driver.on_boundary(5)
        rotate = [c for c in self.ops.calls if c[0] == "rotate"][0]
        self.assertEqual(rotate[1], (5, 50))  # effective_epoch = e (P2-R68), seats at h = e * E

    def test_keygen_failure_pauses_certification(self):
        self.ops.keygen_fails = True
        report = self.driver.on_boundary(5)
        self.assertEqual(self.names(), [("keygen", 50)])
        self.assertEqual(report["action"], "paused")
        self.assertIn("keygen aborted", report["reason"])
        report = self.driver.on_boundary(6)  # still stale seats: retry the handover, never certify
        self.assertNotIn("checkpoint", [n for n, _ in self.names()])
        self.assertEqual((report["action"], report["lag_epochs"]), ("paused", 3))
        rotate_epochs = [c[1][0] for c in self.ops.calls if c[0] == "rotate"]
        self.assertEqual(rotate_epochs, [])
        self.ops.keygen_fails = False
        report = self.driver.on_boundary(7)  # recovers: the rotation is still dated at the change epoch
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "rotate"], [5])
        self.assertEqual(report["action"], "handover")
        self.assertEqual([c[1] for c in self.ops.calls if c[0] == "checkpoint"],
                         [(5, self.new_id), (6, self.new_id), (7, self.new_id)])  # catches up: lag, not a gap

    def test_rotation_not_landed_by_its_deadline_pauses(self):
        self.chain.lands = False
        report = self.driver.on_boundary(5)
        self.assertEqual(report["action"], "paused")
        self.assertIn("not pending on the chain", report["reason"])
        self.assertNotIn("checkpoint", [n for n, _ in self.names()])
        self.assertGreaterEqual(self.clock.now, 300)
        self.assertEqual(self.driver.committee_seats, OLD)
        report = self.driver.on_boundary(6)
        self.assertEqual(report["lag_epochs"], 3)

    def test_a_rotation_pending_from_an_earlier_try_is_not_submitted_again(self):
        self.chain.lands = False
        self.driver.on_boundary(5)
        self.chain.pending = (key_id(self.ops.new_key), 5)  # it landed late
        report = self.driver.on_boundary(6)
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "rotate"], [5])
        self.assertEqual(report["action"], "handover")
        # the retry reuses the key whose rotation was submitted: a second keygen would make a key
        # the chain refuses while the first is pending
        self.assertEqual([c[0] for c in self.ops.calls].count("keygen"), 1)

    def test_seats_changing_back_resumes_the_old_committee(self):
        self.ops.keygen_fails = True
        self.driver.on_boundary(5)
        self.change_at = 99  # the set returns to the committee's seats
        report = self.driver.on_boundary(6)
        self.assertEqual(report["action"], "checkpoint")
        self.assertEqual(self.ops.calls[-1][1], (6, "old"))


    # --- review findings (2026-11-13)

    def test_a_retry_after_the_members_signed_resubmits(self):
        """Finding 3: members sign one rotation per key; a retry re-submits what they signed."""
        self.chain.lands = False
        self.assertEqual(self.driver.on_boundary(5)["action"], "paused")
        self.chain.lands = True
        report = self.driver.on_boundary(6)
        self.assertEqual(report["action"], "handover", report)
        self.assertEqual([n for n, _ in self.names() if n in ("rotate", "resubmit")], ["rotate", "resubmit"])

    def test_seats_changing_back_after_submission_finish_the_handover(self):
        """Finding 4: once a rotation is submitted the old key cannot certify e or later."""
        self.chain.lands = False
        self.driver.on_boundary(5)
        self.chain.seats_by_epoch = lambda e: NEW if e == 5 else OLD  # the set returns at 6
        self.chain.lands = True
        report = self.driver.on_boundary(6)
        self.assertEqual(self.driver.committee, self.new_id)  # finished, not the old committee back
        self.assertEqual(self.driver.committee_seats, NEW)  # the seats it was keyed for, at 5
        self.assertEqual([c[1] for c in self.ops.calls if c[0] == "checkpoint"], [(5, self.new_id)])
        # epoch 6 has the old seats again: another handover (the chain never reuses the old key)
        self.assertEqual(report["action"], "paused")
        self.assertIn("seats at epoch 6 differ", report["reason"])

    def test_a_checkpoint_that_did_not_land_pauses_and_is_retried(self):
        """Finding 5: a missed epoch is retried, never skipped."""
        self.ops.fail_checkpoint[4] = 1
        report = self.driver.on_boundary(4)
        self.assertEqual(report["action"], "paused")
        self.assertIn("checkpoint 4 did not land", report["reason"])
        self.change_at = 99
        report = self.driver.on_boundary(5)
        self.assertEqual(report["action"], "checkpoint")
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "checkpoint"], [4, 4, 5])
        self.assertEqual(report["lag_epochs"], 0)

    def test_a_refused_checkpoint_pauses_instead_of_raising(self):
        self.ops.fail_checkpoint[4] = "raise"
        report = self.driver.on_boundary(4)
        self.assertEqual(report["action"], "paused")
        self.assertIn("stale seats", report["reason"])

    def test_a_second_change_during_a_paused_handover(self):
        """Finding 2: the new committee holds the seats at the change epoch; epochs whose seats
        differ again are not certified by it, and hand over again, never skipped or raised."""
        newer = NEW + [["E", 1]]
        self.chain.seats_by_epoch = lambda e: OLD if e < 5 else (NEW if e == 5 else newer)
        self.ops.keygen_fails = True
        self.driver.on_boundary(5)
        self.ops.keygen_fails = False
        report = self.driver.on_boundary(6)  # completes the handover dated 5, keyed for seats(5)
        self.assertEqual(self.driver.committee_seats, NEW)
        self.assertEqual([c[1] for c in self.ops.calls if c[0] == "checkpoint"], [(5, self.new_id)])
        self.assertEqual(report["action"], "paused")
        self.assertIn("seats at epoch 6 differ", report["reason"])
        self.ops.new_key = b"\x08" * 1952
        report = self.driver.on_boundary(7)  # the next handover is dated 6, the first epoch it missed
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "rotate"], [5, 6])
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "checkpoint"], [5, 6, 7])
        self.assertEqual(report["action"], "handover")

    def test_a_missed_epoch_before_a_change_is_retried_then_handed_over(self):
        """P2-R68: certificate e-1 lands (retried by the old committee) before the handover."""
        self.ops.fail_checkpoint[4] = 1
        self.driver.on_boundary(4)
        report = self.driver.on_boundary(5)
        self.assertEqual([c[1] for c in self.ops.calls if c[0] == "checkpoint"],
                         [(4, "old"), (4, "old"), (5, self.new_id)])
        self.assertEqual((report["action"], report.get("skipped")), ("handover", []))

    def test_a_missed_epoch_before_a_change_is_skipped_at_its_deadline(self):
        """P2-R68: ... or is skipped at its deadline, reported, and never blocks the handover."""
        self.ops.fail_checkpoint[4] = 2
        self.driver.on_boundary(4)
        report = self.driver.on_boundary(5)
        self.assertEqual(report["skipped"], [4])
        self.assertEqual(self.driver.committee_seats, NEW)
        self.assertEqual([c[1] for c in self.ops.calls if c[0] == "checkpoint"],
                         [(4, "old"), (4, "old"), (5, self.new_id)])
        self.assertEqual(report["action"], "handover")

    def test_a_missed_boundary_dates_the_handover_at_the_first_changed_epoch(self):
        self.driver.on_boundary(4)
        report = self.driver.on_boundary(6)  # boundary 5 never reached the driver
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "rotate"], [5])
        self.assertEqual([c[1] for c in self.ops.calls if c[0] == "checkpoint"],
                         [(4, "old"), (5, self.new_id), (6, self.new_id)])
        self.assertEqual(report["action"], "handover")

    def test_an_explicit_skip_is_recorded_and_the_next_epoch_proceeds(self):
        """Task 9 step 1: a checkpoint past its window (h + E) is skipped, recorded, not retried."""
        self.ops.fail_checkpoint[4] = "skip"
        self.change_at = 99
        report = self.driver.on_boundary(4)
        self.assertEqual((report["action"], self.driver.skipped), ("checkpoint", [4]))
        report = self.driver.on_boundary(5)
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "checkpoint"], [4, 5])
        self.assertEqual(self.driver.skipped, [4])

    def test_an_epoch_past_its_window_is_skipped_without_reading_it(self):
        """Run 1 (2026-11-13): the node prunes below its evidence window; an epoch whose
        window (e + 1) * E has passed cannot be certified, so it is skipped unread."""
        self.change_at = 99
        self.ops.fail_checkpoint[4] = 1
        self.driver.on_boundary(4)  # 4 missed
        self.chain.head, self.chain.pruned_below = 61, 55  # epoch 4's data (height 40) pruned
        report = self.driver.on_boundary(6)
        self.assertEqual(self.driver.skipped, [4, 5])
        self.assertEqual([c[1][0] for c in self.ops.calls if c[0] == "checkpoint"], [4, 6])
        self.assertEqual(report["action"], "checkpoint")


class NodeChainTest(unittest.TestCase):
    """Dry run (2026-11-14): a daemon restarted mid-epoch read seats_at(e*E) after the node had
    pruned it, and lost the epoch. If this member already checked tower-e, its check compared the
    seats at e*E with the committee's (stale-seat refusal, P2-R66): the stored seats stand in."""

    class Member:
        epoch_length = 10

        def __init__(self, checked=()):
            self.state = {"seat_vector": {"seats": OLD}, "requests": {f"tower-{e}": {} for e in checked}}

        def load(self, epoch):
            return self.state

        def seats_at(self, height):
            raise HD.MEMBER.Refused(f"node RPC validators: height {height} is not available, lowest height is 99")

    def test_a_checked_epoch_falls_back_to_the_stored_seats(self):
        chain = HD.NodeChain(self.Member(checked=[4]), mpc_epoch=0)
        self.assertEqual(chain.seats_at(40), OLD)

    def test_an_unchecked_epoch_still_refuses(self):
        with self.assertRaisesRegex(HD.MEMBER.Refused, "not available"):
            HD.NodeChain(self.Member(checked=[3]), mpc_epoch=0).seats_at(40)

    def test_other_refusals_are_not_masked(self):
        m = self.Member(checked=[4])
        m.seats_at = lambda h: (_ for _ in ()).throw(HD.MEMBER.Refused("node RPC validators: connection refused"))
        with self.assertRaisesRegex(HD.MEMBER.Refused, "connection refused"):
            HD.NodeChain(m, mpc_epoch=0).seats_at(40)


if __name__ == "__main__":
    unittest.main()
