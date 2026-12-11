"""P2-R78: set_committee_key.py, the private class-3 SetCommitteeKey proposal script.

Encoding is checked byte for byte against fixtures/set_committee_key_vectors.json, which the
Rust encoder wrote (fixtures/set_committee_key_vectors.gen.rs, built outside the dytallix checkout
against its dytallix-protocol-types). Each node refusal the script mirrors has a test, with the
boundary that the node accepts."""
import hashlib
import json
import pathlib
import sys
import tempfile
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))

import set_committee_key as SCK  # noqa: E402

VECTORS = json.loads((REPO / "script_tests" / "fixtures" / "set_committee_key_vectors.json").read_text())["vectors"]
KEY = bytes((i * 7 + 3) % 256 for i in range(1952))
OTHER = bytes((i * 5 + 1) % 256 for i in range(1952))


def kid(key):
    return hashlib.sha3_256(key).hexdigest()


def tower(last=None, current_from=0, current=OTHER, pending=None):
    status = {"certified_height": 0, "last_certified_epoch": last, "frozen": False,
              "key_id_hex": kid(current), "epoch_length": 10}
    keys = {"current_key_id_hex": kid(current), "current_effective_epoch": current_from, "floor_epoch": 0,
            "pending": pending, "max_key_age_epochs": 100}
    return status, keys


class Encoding(unittest.TestCase):
    def test_rust_vectors(self):
        self.assertEqual(len(VECTORS), 2)
        for v in VECTORS:
            key = bytes.fromhex(v["public_key_hex"])
            data = SCK.action_data(key, v["effective_epoch"])
            self.assertEqual(data.hex(), v["action_data_hex"])
            self.assertEqual(SCK.action_digest(SCK.CLASS_COMMITTEE, data).hex(), v["action_digest_hex"])
            action = SCK.proposal_action(v["proposal_id"], key, v["effective_epoch"])
            self.assertEqual(action, json.loads(v["action_json"]))

    def test_full_vector_is_the_test_key(self):
        self.assertEqual(VECTORS[1]["public_key_hex"], KEY.hex())
        self.assertEqual(len(SCK.action_data(KEY, 1)), 4 + 8 + 1952 + 8)

    def test_body_takes_the_proposal_in_place_of_the_template_action(self):
        template = {"domain": {"chain_id": "c"}, "spending_nonce": "4", "memo": "",
                    "actions": [{"type": "GovernanceDeposit", "proposal_id": "7", "amount_udgt": "1"}]}
        action = SCK.proposal_action(7, KEY, 3)
        body = SCK.with_action(template, action)
        self.assertEqual(body["actions"], [action])
        self.assertEqual(body["spending_nonce"], "4")
        self.assertEqual(template["actions"][0]["type"], "GovernanceDeposit")  # not mutated
        for bad in ([], [template["actions"][0]] * 2, [{"type": "GovernanceVote", "proposal_id": "7"}],
                    [{"type": "GovernanceDeposit", "proposal_id": "8", "amount_udgt": "1"}]):
            with self.assertRaises(SCK.Refused):
                SCK.with_action(dict(template, actions=bad), action)

    def test_context_from_views(self):
        committed = {"chain_id": "c", "genesis_digest": "11" * 32, "height": "5", "app_hash": "22" * 32}
        profile = {"version": 1, "context": committed}
        account = {"version": 1, "context": committed,
                   "domain": {"network": 3, "chain_id": "c", "genesis_digest": "11" * 32, "account_id": "33" * 32},
                   "account_id": "33" * 32, "address": "a", "current_key": {"algorithm": "mldsa65", "public_key": [1, 2]},
                   "authorization_generation": "0", "spending_nonce": "4", "protected": False,
                   "profile_digest": "44" * 32}
        self.assertEqual(SCK.context_from_views(profile, account), {
            "domain": {"network": 3, "chain_id": "c", "genesis_digest": [0x11] * 32, "account_id": [0x33] * 32},
            "current_key": {"algorithm": "mldsa65", "public_key": [1, 2]},
            "authorization_generation": "0", "spending_nonce": "4", "committed": committed,
            "profile_digest": [0x44] * 32, "protected": False})
        with self.assertRaises(SCK.Refused):
            SCK.context_from_views({"context": dict(committed, height="6")}, account)


class PreChecks(unittest.TestCase):
    def refused(self, rule, *args, **kw):
        with self.assertRaises(SCK.Refused) as caught:
            SCK.precheck(*args, **kw)
        self.assertIn(rule, str(caught.exception))

    def test_length(self):
        status, keys = tower()
        for key in (KEY[:-1], KEY + b"\0", b""):
            self.refused("GOVERNANCE_TOWER_KEY", key, 5, status, keys)
        SCK.precheck(KEY, 5, status, keys)

    def test_floor_is_next_epoch_after_last_certified(self):
        status, keys = tower(last=9, current_from=4)
        self.assertEqual(SCK.tower_floor(status, keys), 10)
        self.refused("GOVERNANCE_TOWER_EPOCH", KEY, 9, status, keys)
        SCK.precheck(KEY, 10, status, keys)  # the node accepts effective_epoch == floor

    def test_floor_is_current_effective_epoch_when_later(self):
        status, keys = tower(last=9, current_from=20)
        self.assertEqual(SCK.tower_floor(status, keys), 20)
        self.refused("GOVERNANCE_TOWER_EPOCH", KEY, 19, status, keys)
        SCK.precheck(KEY, 20, status, keys)

    def test_floor_before_any_certificate(self):
        status, keys = tower(last=None, current_from=0)
        self.assertEqual(SCK.tower_floor(status, keys), 0)
        SCK.precheck(KEY, 0, status, keys)
        status, keys = tower(last=None, current_from=3)
        self.refused("GOVERNANCE_TOWER_EPOCH", KEY, 2, status, keys)

    def test_no_floor_after_last_epoch(self):
        status, keys = tower(last=2**64 - 1)
        self.refused("GOVERNANCE_TOWER_EPOCH", KEY, 2**64 - 1, status, keys)

    def test_epoch_out_of_u64(self):
        status, keys = tower()
        self.refused("effective_epoch", KEY, -1, status, keys)
        self.refused("effective_epoch", KEY, 2**64, status, keys)

    def test_current_key_reused(self):
        status, keys = tower(current=KEY)
        self.refused("GOVERNANCE_TOWER_KEY_REUSED", KEY, 5, status, keys)

    def test_pending_key_reused(self):
        status, keys = tower(pending={"key_id_hex": kid(KEY).upper(), "effective_epoch": 9})
        self.refused("GOVERNANCE_TOWER_KEY_REUSED", KEY, 5, status, keys)
        status, keys = tower(pending={"key_id_hex": kid(OTHER[::-1]), "effective_epoch": 9})
        SCK.precheck(KEY, 5, status, keys)

    def test_key_introduced_by_a_rotation_reused(self):
        status, keys = tower()
        self.refused("GOVERNANCE_TOWER_KEY_REUSED", KEY, 5, status, keys, rotation={"encoded_hex": "00"})
        SCK.precheck(KEY, 5, status, keys, rotation=None)

    def test_profile_action_bound(self):
        status, keys = tower()
        self.refused("max_governance_action_bytes", KEY, 5, status, keys, max_action_bytes=1971)
        SCK.precheck(KEY, 5, status, keys, max_action_bytes=1972)


class Node(unittest.TestCase):
    def test_loopback_only(self):
        for url in ("http://127.0.0.1:26657", "http://[::1]:26657"):
            SCK.loopback(url)
        for url in ("http://10.0.0.5:26657", "http://localhost:26657", "https://127.0.0.1:1", "127.0.0.1:1"):
            with self.assertRaises(SCK.Refused):
                SCK.loopback(url)

    def test_capture_retries_until_one_height(self):
        class FakeNode:
            calls = 0

            def query(self, path):
                FakeNode.calls += 1
                h = "5" if FakeNode.calls <= 3 else "6"  # first round straddles a block
                ctx = {"chain_id": "c", "genesis_digest": "11" * 32, "height": h, "app_hash": "22" * 32}
                if path == "/ordinary/profile_v3" and FakeNode.calls <= 3:
                    ctx = dict(ctx, height="6")
                return {"version": 1, "context": ctx}
        views = SCK.capture_views(FakeNode(), "33" * 32, attempts=3)
        self.assertEqual({v["context"]["height"] for v in views.values()}, {"6"})


class Commands(unittest.TestCase):
    """The CLI argv the script runs (dytallix-cli at towers/public-hooks), and submit's dry run."""

    def test_sign_argv_and_body_check(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            action = SCK.proposal_action(7, KEY, 5)
            (d / "proposal.json").write_text(json.dumps({"proposal_id": 7, "public_key_hex": KEY.hex(),
                                                         "effective_epoch": 5}))
            (d / "body.json").write_text(json.dumps({"actions": [action]}))
            runs = []
            SCK.sign(d, "/x/dytallix", wallet="ops", key_file=None, run=lambda argv, **kw: runs.append(argv))
            self.assertEqual(runs[0][:3], ["/x/dytallix", "governance", "sign"])
            self.assertIn("--wallet", runs[0])
            self.assertEqual(runs[0][runs[0].index("--body") + 1], str(d / "body.json"))
            (d / "body.json").write_text(json.dumps({"actions": [SCK.proposal_action(7, KEY, 6)]}))
            with self.assertRaises(SCK.Refused):
                SCK.sign(d, "/x/dytallix", wallet="ops", key_file=None, run=lambda argv, **kw: runs.append(argv))
            self.assertEqual(len(runs), 1)

    def test_submit_is_dry_run_without_yes(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "proposal.json").write_text(json.dumps({"proposal_id": 7, "public_key_hex": KEY.hex(),
                                                         "effective_epoch": 5}))
            (d / "signed.json").write_text(json.dumps({"body": {"actions": [SCK.proposal_action(7, KEY, 5)]},
                                                       "signature": []}))
            status, keys = tower()

            class FakeNode:
                url = "http://127.0.0.1:26657"

                def query(self, path):
                    return {"/tower/status": status, "/tower/keys": keys,
                            "/ordinary/profile_v3": {"next_proposal_id": "7"}}.get(path)
            runs = []
            report = SCK.submit(d, "/x/dytallix", FakeNode(), yes=False, run=lambda argv, **kw: runs.append(argv))
            self.assertEqual(report["status"], "dry_run")
            self.assertEqual(runs, [])
            SCK.submit(d, "/x/dytallix", FakeNode(), yes=True, run=lambda argv, **kw: runs.append(argv))
            self.assertEqual(runs[0][:3], ["/x/dytallix", "governance", "submit"])
            self.assertEqual(runs[0][runs[0].index("--endpoint") + 1], "http://127.0.0.1:26657")
            keys["current_key_id_hex"] = kid(KEY)  # rechecked at submit: now refused
            with self.assertRaises(SCK.Refused):
                SCK.submit(d, "/x/dytallix", FakeNode(), yes=True, run=lambda argv, **kw: runs.append(argv))
            keys["current_key_id_hex"] = kid(OTHER)

            class Taken(FakeNode):
                def query(self, path):
                    return {"next_proposal_id": "8"} if path == "/ordinary/profile_v3" else super().query(path)
            with self.assertRaises(SCK.Refused):
                SCK.submit(d, "/x/dytallix", Taken(), yes=True, run=lambda argv, **kw: runs.append(argv))


class Prepare(unittest.TestCase):
    """prepare's dytallix-cli argv (clap fields in governance.rs:44-57, 218-228) and its refusals."""
    CTX = {"chain_id": "c", "genesis_digest": "11" * 32, "height": "50", "app_hash": "22" * 32}

    def node(self, chain="c", enabled=True, tower_keys=None):
        ctx, (status, keys) = self.CTX, tower()
        account = {"version": 1, "context": ctx, "domain": {"network": 3, "chain_id": chain,
                   "genesis_digest": "11" * 32, "account_id": "33" * 32}, "account_id": "33" * 32,
                   "address": "a", "current_key": {"algorithm": "mldsa65", "public_key": [1]},
                   "authorization_generation": "0", "spending_nonce": "4", "protected": False,
                   "profile_digest": "44" * 32}
        views = {"/ordinary/profile": {"version": 1, "context": dict(ctx, chain_id=chain)},
                 "/ordinary/account/" + "33" * 32: dict(account, context=dict(ctx, chain_id=chain)),
                 "/ordinary/profile_v3": {"version": 1, "context": dict(ctx, chain_id=chain), "enabled": enabled,
                                          "fee_profile": {"max_governance_action_bytes": 4096} if enabled else None,
                                          "next_proposal_id": "7" if enabled else "0"},
                 "/tower/status": status, "/tower/keys": tower_keys or keys}

        class FakeNode:
            url = "http://127.0.0.1:26657"

            def query(self, path):
                return views.get(path)
        return FakeNode()

    def args(self, d, **kw):
        (d / "pk.hex").write_text(KEY.hex() + "\n")
        a = dict(cli="/x/dytallix", chain_id="c", proposer="33" * 32, public_key_hex_file=str(d / "pk.hex"),
                 effective_epoch=5, gas_limit=900000, maximum_fee_udrt=123, expiry_blocks=40, memo="m", out=str(d / "o"))
        a.update(kw)
        return type("A", (), a)

    def fake_cli(self, runs):
        def run(argv):
            runs.append(argv)
            if argv[2:4] == ["prepare", "deposit"]:
                o = pathlib.Path(argv[argv.index("--output") + 1])
                o.write_text(json.dumps({"spending_nonce": "4", "actions": [{"type": "GovernanceDeposit",
                             "proposal_id": argv[argv.index("--proposal-id") + 1], "amount_udgt": "1"}]}))
        return run

    def test_prepare(self):
        with tempfile.TemporaryDirectory() as d:
            d, runs = pathlib.Path(d), []
            out = SCK.prepare(self.args(d), self.node(), run=self.fake_cli(runs))
            self.assertEqual([r[1:4] for r in runs], [["governance", "prepare", "deposit"],
                                                      ["governance", "inspect", "--profile"]])
            argv, o = runs[0], d / "o"
            flag = lambda name: argv[argv.index(name) + 1]  # noqa: E731
            for name, value in (("--profile", o / "profile.json"), ("--account", o / "account.json"),
                                ("--context", o / "context.json"),
                                ("--governance-profile", o / "governance-profile.json"),
                                ("--proposal-id", "7"), ("--amount-udgt", "1"), ("--memo", "m"),
                                ("--expiry-height", str(50 + 1 + 40)), ("--gas-limit", "900000"),
                                ("--maximum-fee-udrt", "123"), ("--output", o / "template.json")):
                self.assertEqual(flag(name), str(value), name)
            self.assertEqual(runs[1][runs[1].index("--body") + 1], str(o / "body.json"))
            body = json.loads((o / "body.json").read_text())
            self.assertEqual(body["actions"], [SCK.proposal_action(7, KEY, 5)])
            self.assertEqual(out["proposal_id"], 7)
            self.assertIn("warning", out)  # not frozen

    def test_refusals(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            for node, kw, words in ((self.node(chain="other"), {}, "serves chain"),
                                    (self.node(enabled=False), {}, "not enabled"),
                                    (self.node(), {"proposer": "zz"}, "account ID")):
                runs = []
                with self.assertRaises(SCK.Refused) as caught:
                    SCK.prepare(self.args(d, **kw), node, run=self.fake_cli(runs))
                self.assertIn(words, str(caught.exception))
                self.assertEqual(runs, [])
            _, keys = tower(last=9)
            status = dict(tower(last=9)[0])
            n = self.node()
            base = n.query
            n.query = lambda p: status if p == "/tower/status" else base(p)
            with self.assertRaises(SCK.Refused) as caught:
                SCK.prepare(self.args(d, effective_epoch=9), n, run=self.fake_cli([]))
            self.assertIn("GOVERNANCE_TOWER_EPOCH", str(caught.exception))


class SubmitRetry(unittest.TestCase):
    def test_retries_only_when_the_chain_advanced(self):
        calls = []

        def run(argv):
            calls.append(argv)
            if len(calls) < 3:
                raise SCK.Refused("governance submit failed (1): the chain advanced between the refresh queries; submit again")
            return "ok"
        self.assertEqual(SCK.run_submit(["/x/dytallix", "governance", "submit"], run=run, attempts=3), "ok")
        self.assertEqual(len(calls), 3)
        calls.clear()

        def rejected(argv):
            calls.append(argv)
            raise SCK.Refused("governance submit failed (1): CheckTx rejected the transaction")
        with self.assertRaises(SCK.Refused):
            SCK.run_submit(["/x"], run=rejected, attempts=3)
        self.assertEqual(len(calls), 1)


if __name__ == "__main__":
    unittest.main()
