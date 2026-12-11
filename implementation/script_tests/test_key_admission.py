"""Rules admit and rot in the member daemon (dytallix finality), without MP-SPDZ.

Rule admit (paper-short, n_rec = 0): a member joins a key-setup run for index e only if it
holds a seat at e E, it has joined fewer than R_key runs for e, and e is the index the chain
schedules next. The R_key budget is per index, kept in one ledger across MPC epochs, so a
coordinator that opens a fresh MPC epoch for the same index gets no fresh budget (Prop.
keybias needs at most R_key runs per index). Rule rot is tested in test_committee_members
(DytallixRotationTest: a key set up for another index is refused).
"""

import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import test_committee_members as T  # noqa: E402 (a module import: its TestCases are not collected twice)

M, StubNode, make_member, tree_digest = T.M, T.StubNode, T.make_member, T.tree_digest
CLI, TOWER_CHAIN, fixture_address = T.CLI, T.TOWER_CHAIN, T.fixture_address
NAME, HEIGHT, LENGTH = T.DytallixFinalityTest.NAME, T.DytallixFinalityTest.HEIGHT, \
    T.DytallixFinalityTest.EPOCH_LENGTH  # index 1
INDEX = HEIGHT // LENGTH


class KeyAdmissionTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.tower = {"last_certified_epoch": None}
        self.keys = {"current_key_id_hex": "aa" * 32, "current_effective_epoch": 0, "pending": None}
        self.node = StubNode(NAME, HEIGHT, self.tower, self.keys)
        self.addCleanup(self.node.close)
        self.m = make_member(self.dir.name, 0, [1, 1, 1, 1], 4, roster=True, finality="dytallix",
                             certificate_version=2, chain_id=TOWER_CHAIN, rpc=self.node.url,
                             latagg_checkpoint=str(CLI), epoch_length=LENGTH, r_key=2,
                             validator_address=fixture_address(NAME))
        self.slot = -1

    def enroll(self, epoch, height=HEIGHT):
        return self.m.enroll({"epoch": epoch, "seats_height": height})

    def installed(self, epoch):
        """Stage installed with every program compiled, as after install-manifest + prepare."""
        state = self.m.load(epoch)
        state["stage"] = "installed"
        state["compiled"] = {self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        self.m.save(state)

    def coin(self, epoch, side_effect=None):
        """One coin run that fails in MP-SPDZ (code 1): a run spent, no rho."""
        self.slot += 1
        outcome = ([("", "")] * len(self.m.parties), [1] * len(self.m.parties), 0.1)
        with mock.patch.object(self.m, "launch", return_value=outcome, side_effect=side_effect):
            return self.m.run({"epoch": epoch, "phase": "coin", "slot": self.slot})

    def ledger(self):
        return json.loads((self.m.state_root / "key-setup-ledger.json").read_text())

    def refused_enroll(self, epoch, pattern, height=HEIGHT):
        before = tree_digest(self.m.state_root) if self.m.state_root.exists() else None
        with self.assertRaisesRegex(M.Refused, pattern):
            self.enroll(epoch, height)
        self.assertEqual(self.m.load(epoch)["stage"], "new")
        if before is not None:
            self.assertEqual(tree_digest(self.m.state_root), before, "a refused enroll stored something")

    # --- (iii) the index the chain schedules next ------------------------------------------

    def test_enroll_records_the_index_and_the_mpc_epoch(self):
        self.enroll(0)
        self.assertEqual(self.m.load(0)["key_index"], INDEX)
        self.assertEqual(self.ledger()["indices"][str(INDEX)],
                         {"runs_used": 0, "mpc_epochs": [0], "adopted": None})

    def test_enroll_refuses_a_height_that_is_not_a_boundary(self):
        self.refused_enroll(0, "not a tower epoch boundary", height=HEIGHT + 1)

    def test_enroll_refuses_an_index_at_or_below_the_current_key(self):
        self.keys["current_effective_epoch"] = INDEX
        self.refused_enroll(0, f"key index {INDEX} is at or below the chain's floor {INDEX}")

    def test_genesis_admits_the_first_keys_own_epoch(self):
        self.keys.update(current_key_id_hex="", current_effective_epoch=INDEX)
        self.enroll(0)
        self.assertEqual(self.m.load(0)["key_index"], INDEX)

    def test_genesis_still_refuses_an_index_before_the_first_keys_epoch(self):
        self.keys.update(current_key_id_hex="", current_effective_epoch=INDEX + 1)
        self.refused_enroll(0, f"at or below the chain's floor {INDEX}.*none yet")

    def test_enroll_refuses_an_index_at_or_below_the_last_certified_epoch(self):
        self.tower["last_certified_epoch"] = INDEX
        self.refused_enroll(0, f"at or below the chain's floor {INDEX}")

    def test_enroll_refuses_an_index_at_or_below_a_pending_key(self):
        self.keys["pending"] = {"key_id_hex": "dd" * 32, "effective_epoch": INDEX}
        self.refused_enroll(0, f"at or below the chain's floor {INDEX}.*pending from {INDEX}")

    def test_a_pending_key_for_an_earlier_index_does_not_stall_the_next_setup(self):
        self.keys["pending"] = {"key_id_hex": "dd" * 32, "effective_epoch": INDEX - 1}
        self.enroll(0)
        self.assertEqual(self.m.load(0)["key_index"], INDEX)

    def test_enroll_fails_closed_without_a_key_schedule(self):
        self.keys.pop("current_effective_epoch")
        self.refused_enroll(0, "key schedule is not integers")

    def test_coin_refused_once_the_chain_moved_on(self):
        self.enroll(0)
        self.installed(0)
        self.keys["pending"] = {"key_id_hex": "dd" * 32, "effective_epoch": INDEX}
        with self.assertRaisesRegex(M.Refused, "pending from 1"):
            self.coin(0)
        self.assertEqual(self.ledger()["indices"][str(INDEX)]["runs_used"], 0)

    def test_an_index_below_one_already_set_up_is_refused(self):
        with self.m.ledger() as ledger:
            ledger["indices"][str(INDEX + 1)] = {"runs_used": 0, "mpc_epochs": [7], "adopted": None}
        self.refused_enroll(0, f"key index {INDEX} is below index {INDEX + 1}")

    # --- (ii) R_key runs per index, across MPC epochs --------------------------------------

    def test_two_mpc_epochs_for_one_index_share_one_budget(self):
        self.enroll(0)
        self.enroll(1)
        self.installed(0)
        self.installed(1)
        self.coin(0)
        self.coin(1)  # each MPC epoch has run once: 2 of r_key 2 for the index
        with self.assertRaisesRegex(M.Refused, "run cap reached for index 1: 2 runs of r_key 2"):
            self.coin(1)
        self.assertEqual(self.m.load(1)["key_setup"]["runs_used"], 1)
        self.assertEqual(self.ledger()["indices"][str(INDEX)]["runs_used"], 2)

    def test_a_fresh_mpc_epoch_for_a_spent_index_is_refused_at_enroll(self):
        self.enroll(0)
        self.installed(0)
        self.coin(0)
        self.coin(0)
        self.refused_enroll(1, "run cap reached for index 1")

    def test_the_run_is_charged_before_launch(self):
        self.enroll(0)
        self.installed(0)
        with self.assertRaises(OSError):
            self.coin(0, side_effect=OSError("launch died"))
        self.assertEqual(self.ledger()["indices"][str(INDEX)]["runs_used"], 1)

    # --- n_rec = 0: one adopted key per index ----------------------------------------------

    def adopt(self, epoch):
        with self.m.ledger() as ledger:
            ledger["indices"][str(INDEX)]["adopted"] = {"mpc_epoch": epoch, "run_id": "ab" * 32,
                                                        "key_id": "cd" * 32}

    def test_an_adopted_index_refuses_a_new_enroll(self):
        self.enroll(0)
        self.adopt(0)
        self.refused_enroll(1, "index 1 already has an adopted key")

    def test_an_adopted_index_refuses_keygen_in_another_mpc_epoch(self):
        self.enroll(0)
        self.enroll(1)
        self.adopt(0)
        state = self.m.load(1)
        state.update(stage="coined", rho="11" * 32,
                     compiled={self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")})
        self.m.save(state)
        self.slot += 1
        with mock.patch.object(self.m, "launch") as launch, \
                self.assertRaisesRegex(M.Refused, "index 1 already has an adopted key"):
            self.m.run({"epoch": 1, "phase": "keygen", "slot": self.slot})
        launch.assert_not_called()

    def test_run_id_binds_chain_index_epoch_and_rho_not_the_local_run_count(self):
        base = {"epoch": 0, "key_index": INDEX, "rho": "11" * 32, "key_setup": {"runs_used": 1}}
        rid = self.m.run_id(base)
        for change in ({"epoch": 1}, {"key_index": INDEX + 1}, {"rho": "12" * 32}):
            with self.subTest(change):
                self.assertNotEqual(self.m.run_id({**base, **change}), rid)
        self.assertEqual(self.m.run_id({**base, "key_setup": {"runs_used": 2}}), rid)

    def test_a_lost_ledger_fails_closed(self):
        self.enroll(0)
        self.installed(0)
        self.coin(0)
        (self.m.state_root / "key-setup-ledger.json").unlink()  # spent runs would come back
        with self.assertRaisesRegex(M.Refused, "ledger is missing but this member's epochs used it"):
            self.coin(0)
        self.refused_enroll(1, "ledger is missing")

    def test_the_ledger_is_per_chain(self):
        with self.m.ledger():
            pass
        (self.m.state_root / "key-setup-ledger.json").write_text(
            json.dumps({"chain_id": "other", "indices": {}}))
        self.refused_enroll(0, "ledger is for chain 'other'")


if __name__ == "__main__":
    unittest.main()
