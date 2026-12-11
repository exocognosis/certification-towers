"""Tests for separated committee members (member.py) that run without MP-SPDZ.

* Floor seat apportionment, and the S > 3N guarantee check.
* install-manifest: a member rejects a manifest that moves seats, replaces its own
  certificate, breaks a pinned fingerprint, or leaves a seat uncovered.
* Job order: phase a only for a request the member checked, phase b only after the
  matching phase a, coin and keygen once each, ports inside the member's range, nothing
  after the rotation. Each refusal happens before any party starts.
* The program hash ignores the order of the schedule's option set and nothing else.
* scrub overwrites and deletes inputs, key shares, TLS keys and MP-SPDZ's memory dumps.
* finality "dytallix" (certificate v2): the member derives the tower certificate message
  from its own node (a stub RPC serving the captured commits) and refuses a request whose
  digest, block_hash, message, height or epoch differ, a node short of h+2, an epoch
  already certified, a frozen tower or another key, and a partial validator page. The
  cometbft path still refuses v2.
* dytallix rotation (Plan 2 Task 6): committee-rotation/v1 only to the member's own incoming
  keygen key (P2-R39/R40), inside admit_rotation's window read from its own node, one rotation
  per outgoing key; refusals store nothing; submit sends committee_rotation.
"""

import base64
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import contextlib
import io
import types
import secrets
import unittest
from unittest import mock
import urllib.parse
import urllib.request

REPO = pathlib.Path(__file__).resolve().parents[1]
SCRIPTS = REPO / "scripts" / "committee_signing"
sys.path.insert(0, str(SCRIPTS))

import dev_node as DN  # noqa: E402
import member as M  # noqa: E402
import mldsa65_ref as R  # noqa: E402


def roster_seed(index):
    return bytes([index + 1]) * 32


def write_roster(root, count, addresses=None):
    """A pinned roster (P2-R45/R55) for validators 0..count-1, with each one's roster key file."""
    import mldsa65_ref as R
    root = pathlib.Path(root)
    entries = []
    for i in range(count):
        (root / f"roster-key-{i}").write_text(roster_seed(i).hex())
        pk = R.keygen_from_seed(roster_seed(i))["public_key"]
        entries.append({"validator_index": i, "address": (addresses or {}).get(i, f"10.0.0.{i + 1}"),
                        "roster_public_key": pk.hex()})
    (root / "roster.json").write_text(json.dumps({"validators": entries}))


def make_member(root, index, powers, seats, roster=False, **extra):
    """A member over a stub MP-SPDZ directory (enough for every check before a launch).
    roster=True pins a roster over all validators and gives this member its roster key."""
    root = pathlib.Path(root)
    if extra.get("finality") == "dytallix":
        extra = {"rotation_key_source": "own-keygen", **extra}  # P2-R39, checked at start
    if roster:
        write_roster(root, len(powers))
        extra = {"roster": "roster.json", "roster_key": f"roster-key-{index}", **extra}
    stub = root / "mp-spdz"
    for rel in ("Programs/Source", "Compiler"):
        (stub / rel).mkdir(parents=True, exist_ok=True)
    (stub / "compile.py").write_text("")
    (root / "set.json").write_text(json.dumps(
        {"validators": [{"public_key": "00", "power": p} for p in powers]}))
    cfg = {"validator_index": index, "validator_set": "set.json", "seats": seats,
           "chain_id": "test-chain", "address": f"10.0.0.{index + 1}", "mpspdz": "mp-spdz",
           "state": f"state-{index}", "port_min": 20000, "port_max": 20999,
           "require_floor_guarantee": False, **extra}
    path = root / f"member-{index}.json"
    path.write_text(json.dumps(cfg))
    return M.Member(path)


def manifest_of(members, epoch=0):
    """Enroll every member and assemble the manifest the coordinator would relay."""
    entries = []
    for m in members:
        r = m.enroll({"epoch": epoch})
        entries.append({k: r[k] for k in ("validator_index", "address", "parties", "certs", "statement_sig")
                        if k in r})
    return {"n": members[0].n, "members": entries}


class FloorSeatsTest(unittest.TestCase):
    def test_floor_rule(self):
        self.assertEqual(M.floor_seats([3, 2, 2], 7), [[0, 1, 2], [3, 4], [5, 6]])
        # floor(w S / W): 255 seats over powers 5, 3, 1 give 141, 85, 28 (254 assigned)
        alloc = M.floor_seats([5, 3, 1], 255)
        self.assertEqual([len(a) for a in alloc], [141, 85, 28])
        self.assertEqual(sum(alloc, []), list(range(254)))
        self.assertEqual(M.floor_seats([1, 100], 10), [[], list(range(9))])

    def test_rejects_bad_powers(self):
        with self.assertRaises(ValueError):
            M.floor_seats([0, 0], 5)

    def test_guarantee_needs_s_above_3n(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError, "S > 3N"):
                make_member(d, 0, [1, 1, 1], 9, require_floor_guarantee=True)
            self.assertEqual(make_member(d, 0, [1, 1, 1], 10, require_floor_guarantee=True).n, 9)

    def test_member_without_seat_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError, "no seat"):
                make_member(d, 0, [1, 100], 10)


class ManifestTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.members = [make_member(self.dir.name, i, [3, 2, 2], 7) for i in range(3)]
        self.manifest = manifest_of(self.members)

    def tearDown(self):
        self.dir.cleanup()

    def install(self, manifest, who=0):
        return self.members[who].install_manifest({"epoch": 0, "manifest": manifest})

    def test_honest_manifest_is_installed_everywhere(self):
        hashes = {self.install(self.manifest, i)["manifest_sha256"] for i in range(3)}
        self.assertEqual(len(hashes), 1)
        work = self.members[0].work(0)
        self.assertTrue(all((work / "Player-Data" / f"P{p}.pem").exists() for p in range(7)))
        self.assertTrue(list((work / "Player-Data").glob("*.0")), "no certificate hash links")
        self.assertEqual(self.members[0].load(0)["addresses"],
                         ["10.0.0.1"] * 3 + ["10.0.0.2"] * 2 + ["10.0.0.3"] * 2)

    def test_moved_seats_are_rejected(self):
        bad = json.loads(json.dumps(self.manifest))
        bad["members"][1]["parties"], bad["members"][2]["parties"] = [3], [4, 5, 6]
        bad["members"][1]["certs"] = {"3": bad["members"][1]["certs"]["3"]}
        with self.assertRaisesRegex(M.Refused, "floor rule"):
            self.install(bad)

    def test_replacing_own_certificate_is_rejected(self):
        bad = json.loads(json.dumps(self.manifest))
        bad["members"][0]["certs"]["0"] = bad["members"][1]["certs"]["3"]
        with self.assertRaisesRegex(M.Refused, "own certificate"):
            self.install(bad)

    def test_pinned_fingerprint_is_enforced(self):
        m = make_member(self.dir.name, 0, [3, 2, 2], 7, state="state-0",
                        peer_fingerprints={"3": "00" * 32})
        with self.assertRaisesRegex(M.Refused, "pinned"):
            m.install_manifest({"epoch": 0, "manifest": self.manifest})

    def test_uncovered_seat_is_rejected(self):
        bad = json.loads(json.dumps(self.manifest))
        del bad["members"][2]
        with self.assertRaisesRegex(M.Refused, "once each"):
            self.install(bad)

    def test_wrong_size_is_rejected(self):
        with self.assertRaisesRegex(M.Refused, "seats"):
            self.install({**self.manifest, "n": 9})

    def test_enroll_once(self):
        with self.assertRaisesRegex(M.Refused, "already enrolled"):
            self.members[0].enroll({"epoch": 0})


class JobOrderTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.members = [make_member(self.dir.name, i, [1, 1, 1], 3) for i in range(3)]
        manifest = manifest_of(self.members)
        for m in self.members:
            m.install_manifest({"epoch": 0, "manifest": manifest})
        self.m = self.members[0]
        state = self.m.load(0)
        state["compiled"] = {self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        self.m.save(state)

    def tearDown(self):
        self.dir.cleanup()

    def run_job(self, phase, **extra):
        self.slot = getattr(self, "slot", -1) + 1
        return self.m.run({"epoch": 0, "phase": phase, "slot": self.slot, **extra})

    def set_state(self, **fields):
        state = self.m.load(0)
        state.update(fields)
        self.m.save(state)

    def test_keygen_before_coin(self):
        with self.assertRaisesRegex(M.Refused, "keygen needs stage coined"):
            self.run_job("keygen")

    def test_coin_twice(self):
        self.set_state(stage="coined", rho="00" * 32)
        with self.assertRaisesRegex(M.Refused, "coin needs stage installed"):
            self.run_job("coin")

    def test_ports_outside_range(self):
        with self.assertRaisesRegex(M.Refused, "not the one this member derives"):
            self.run_job("coin", port_base=20998)

    def test_unknown_phase(self):
        self.set_state(compiled={**self.m.load(0)["compiled"], self.m.name("key")[0]: "h"})
        with self.assertRaisesRegex(M.Refused, "not run by members"):
            self.run_job("key")

    def test_uncompiled_program(self):
        self.set_state(compiled={})
        with self.assertRaisesRegex(M.Refused, "not compiled here"):
            self.run_job("coin")

    def test_phase_a_needs_a_checked_request(self):
        self.set_state(stage="keyed", requests={})
        with self.assertRaisesRegex(M.Refused, "not checked by this member"):
            self.run_job("a", request_id="r1")

    def test_phase_b_needs_matching_a(self):
        request = {"type": "checkpoint", "height": 5, "message": "", "mu": "00" * 64,
                   "attempts": 0, "signed": False}
        self.set_state(stage="keyed", requests={"r1": request, "r2": dict(request)})
        with self.assertRaisesRegex(M.Refused, "matching phase a"):
            self.run_job("b", request_id="r1")
        self.set_state(pending={"request_id": "r2", "c_tildes": ["00" * 48]})
        with self.assertRaisesRegex(M.Refused, "matching phase a"):
            self.run_job("b", request_id="r1")
        # a pending phase a of another request no longer blocks phase a (whole-branch review,
        # 2026-11-14): it is an aborted attempt, dropped (test_a_stale_pending_phase_a_...)
        try:
            self.run_job("a", request_id="r1")
        except M.Refused as e:
            self.assertNotIn("pending", str(e))

    def test_signed_request_and_rotation_end_signing(self):
        request = {"type": "checkpoint", "height": 5, "message": "", "mu": "00" * 64,
                   "attempts": 1, "signed": True}
        self.set_state(stage="keyed", requests={"r1": request})
        with self.assertRaisesRegex(M.Refused, "already signed"):
            self.run_job("a", request_id="r1")
        self.set_state(rotated=True)
        with self.assertRaisesRegex(M.Refused, "rotation"):
            self.run_job("a", request_id="r1")

    def test_lower_height_after_a_higher_one_is_signed(self):
        """Both checked while neither was signed; once 200 is signed, 100 must not be."""
        low = {"type": "checkpoint", "height": 100, "message": "", "mu": "00" * 64,
               "attempts": 0, "signed": False}
        high = {**low, "height": 200, "signed": True}
        self.set_state(stage="keyed", requests={"low": low, "high": high}, last_height=200)
        with self.assertRaisesRegex(M.Refused, "not above 200"):
            self.run_job("a", request_id="low")

    def test_check_needs_key(self):
        with self.assertRaisesRegex(M.Refused, "epoch key"):
            self.m.check({"epoch": 0, "request_id": "r1", "request": {"type": "checkpoint"}})


class PhaseTimeoutTest(unittest.TestCase):
    def test_hung_parties_are_killed(self):
        """A party that never exits (a peer that never connects) is killed at the deadline."""
        with tempfile.TemporaryDirectory() as d:
            hang = pathlib.Path(d) / "mp-spdz" / "hang.x"
            hang.parent.mkdir(parents=True)
            hang.write_text("#!/bin/sh\nsleep 120\n")
            hang.chmod(0o755)
            members = [make_member(d, i, [1, 1, 1], 3, protocol="hang.x") for i in range(3)]
            manifest = manifest_of(members)
            m = members[0]
            m.install_manifest({"epoch": 0, "manifest": manifest})
            state = m.load(0)
            state["compiled"] = {m.name("coin")[0]: "h"}
            m.save(state)
            start = time.time()
            reply = m.run({"epoch": 0, "phase": "coin", "slot": 0, "timeout_s": 2})
            self.assertLess(time.time() - start, 30)
            party = reply["parties"]["0"]
            self.assertNotEqual(party["code"], 0)
            self.assertIn("timed out", party["stderr"])
            self.assertEqual(m.load(0)["stage"], "installed")  # nothing advanced


class ProgramHashTest(unittest.TestCase):
    def test_option_order_is_canonical(self):
        with tempfile.TemporaryDirectory() as d:
            work = pathlib.Path(d)
            (work / "Programs" / "Schedules").mkdir(parents=True)
            (work / "Programs" / "Bytecode").mkdir(parents=True)
            sch = work / "Programs" / "Schedules" / "p.sch"
            bc = work / "Programs" / "Bytecode" / "p-0.bc"
            bc.write_bytes(b"\x01\x02")
            sch.write_text("1\n1\np-0:1\n1\n0\n\nlgp:20\nopts: edabit split\n")
            first = M.program_hash(work, "p")
            sch.write_text("1\n1\np-0:1\n1\n0\n\nlgp:20\nopts: split edabit\n")
            self.assertEqual(M.program_hash(work, "p"), first)
            sch.write_text("1\n1\np-0:1\n1\n0\n\nlgp:21\nopts: split edabit\n")
            self.assertNotEqual(M.program_hash(work, "p"), first)
            sch.write_text("1\n1\np-0:1\n1\n0\n\nlgp:20\nopts: edabit split\n")
            bc.write_bytes(b"\x01\x03")
            self.assertNotEqual(M.program_hash(work, "p"), first)


class PrecompiledTest(unittest.TestCase):
    """A member on a host too small to compile takes another host's program by stamp."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        self.src = self.root / "pre"
        self.src.mkdir()
        self.m = make_member(self.root, 0, [1, 1, 1], 3, precompiled="pre", precompiled_wait=0.5)
        self.work = self.root / "work"

    def tearDown(self):
        self.tmp.cleanup()

    def publish(self, stamp, tapes=(b"\x01",)):
        (self.src / "p.sch").write_text("1\n1\np-0:1\n1\n0\n\nlgp:20\nopts: a b\n")
        for i, t in enumerate(tapes):
            (self.src / f"p-{i}.bc").write_bytes(t)
        (self.src / "p.stamp").write_text(stamp)

    def test_takes_matching_stamp_and_hashes_the_same(self):
        self.publish("s1", (b"\x01", b"\x02"))
        (self.work / "Programs" / "Bytecode").mkdir(parents=True)
        (self.work / "Programs" / "Bytecode" / "p-7.bc").write_bytes(b"stale")
        self.m.take_precompiled(self.work, "p", "s1")
        self.assertEqual((self.work / "Programs" / "Schedules" / "p.stamp").read_text(), "s1")
        self.assertFalse((self.work / "Programs" / "Bytecode" / "p-7.bc").exists())
        # same files as the source: the hash the coordinator compares is the source's hash
        ref = self.root / "ref"
        (ref / "Programs" / "Schedules").mkdir(parents=True)
        (ref / "Programs" / "Bytecode").mkdir(parents=True)
        (ref / "Programs" / "Schedules" / "p.sch").write_bytes((self.src / "p.sch").read_bytes())
        for f in self.src.glob("p-*.bc"):
            (ref / "Programs" / "Bytecode" / f.name).write_bytes(f.read_bytes())
        self.assertEqual(M.program_hash(self.work, "p"), M.program_hash(ref, "p"))

    def test_refuses_a_different_stamp_after_the_wait(self):
        self.publish("other")
        with self.assertRaises(M.Refused):
            self.m.take_precompiled(self.work, "p", "s1")
        self.assertFalse((self.work / "Programs" / "Schedules" / "p.stamp").exists())


class ScrubTest(unittest.TestCase):
    def test_scrub_removes_secrets_only(self):
        with tempfile.TemporaryDirectory() as d:
            m = make_member(d, 1, [1, 1, 1], 3)
            m.enroll({"epoch": 0})
            work = m.work(0)
            secrets_ = ["Player-Data/Input-P1-0", "Player-Data/Memory-B-P1", "Player-Data/Memory-Sp-P1",
                        "Persistence/Transactions-P1.data", "Persistence/Transactions-clear-P1.data"]
            for rel in secrets_:
                (work / rel).write_bytes(b"secret")
            (work / "Player-Data" / "Memory-B-P0").write_bytes(b"another member's")
            reply = m.scrub({"epoch": 0})
            for rel in secrets_ + ["Player-Data/P1.key"]:
                self.assertFalse((work / rel).exists(), rel)
                self.assertIn(rel, reply["scrubbed"])
            self.assertTrue((work / "Player-Data" / "P1.pem").exists())
            self.assertTrue((work / "Player-Data" / "Memory-B-P0").exists())
            self.assertEqual(m.load(0)["stage"], "scrubbed")


class CliTest(unittest.TestCase):
    def test_unknown_command_over_ssh_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            make_member(d, 0, [1, 1, 1], 3)
            p = subprocess.run([sys.executable, str(SCRIPTS / "member.py"), "--config",
                                str(pathlib.Path(d) / "member-0.json"), "--ssh"],
                               input="{}", capture_output=True, text=True,
                               env={"SSH_ORIGINAL_COMMAND": "member.py rm -rf /", "PATH": "/usr/bin:/bin"})
            self.assertEqual(p.returncode, 2)
            self.assertIn("unknown command", p.stdout)

    def test_refusal_is_a_json_error(self):
        with tempfile.TemporaryDirectory() as d:
            make_member(d, 0, [1, 1, 1], 3)
            p = subprocess.run([sys.executable, str(SCRIPTS / "member.py"), "--config",
                                str(pathlib.Path(d) / "member-0.json"), "run"],
                               input=json.dumps({"epoch": 0, "phase": "a", "slot": 0}),
                               capture_output=True, text=True)
            self.assertEqual(p.returncode, 1)
            self.assertIn("not compiled here", json.loads(p.stdout)["error"])

    def test_request_nested_too_deep_is_a_json_error(self):
        with tempfile.TemporaryDirectory() as d:
            make_member(d, 0, [1, 1, 1], 3)
            p = subprocess.run([sys.executable, str(SCRIPTS / "member.py"), "--config",
                                str(pathlib.Path(d) / "member-0.json"), "check"],
                               input="[" * 100_000 + "]" * 100_000,
                               capture_output=True, text=True)
            self.assertEqual(p.returncode, 1, p.stderr)
            self.assertIn("RecursionError", json.loads(p.stdout)["error"])


# ---------------------------------------------------------------- dytallix finality

FIXTURES = REPO / "tests" / "fixtures" / "dytallix" / "commits"
TARGET = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", REPO / "target"))
CLI = TARGET / "debug" / "latagg-checkpoint"
TOWER_CHAIN = "tower-e2e-local"
FINAL_H24172 = "../final/h24172"  # the gate48 devnet capture, with its own -next-* files


class StubNode(DN.DevNode):
    """A node's RPC from captured fixtures: block?height=, validators?height=&page=&per_page=,
    status and abci_query?path="/tower/status" or "/tower/keys", as CometBFT's URI
    interface serves them (dev_node.DevNode, serving dev_node.fixture_state(FIXTURES, name,
    height): blocks h..h+2 and the sets at h and h+1, P2-R69)."""

    def __init__(self, name, height, tower, keys):
        self.height = height
        state = DN.fixture_state(FIXTURES, name, height)
        files = {("block", int(h)): pathlib.Path(p).read_bytes() for h, p in state["blocks"].items()}
        super().__init__(TOWER_CHAIN, latest=height + 2, tower=tower, keys=keys, files=files)
        # the set at h, which tests replace or edit, and the set at h+1
        self.validators, self.next_validators = (
            json.loads(pathlib.Path(state["validators"][str(h)]).read_text()) for h in (height, height + 1))

    def validators_at(self, height):
        return {self.height: self.validators, self.height + 1: self.next_validators}.get(height)


def fixture_seat_vector(name, height, index=0):
    """The seat vector (P2-R66) of the dytallix fixtures' set at S = 4: four validators of
    equal power, one seat each, parties in the node's order; `index` is the member's."""
    validators = json.loads((FIXTURES / f"{name}-validators.json").read_text())["result"]["validators"]
    return {"height": height, "n": len(validators), "parties": [index],
            "seats": [[v["address"].upper(), 1] for v in validators]}


def fixture_address(name, index=0):
    return json.loads((FIXTURES / f"{name}-validators.json").read_text())["result"]["validators"][index]["address"]


def cli_message(name, epoch, height):
    """The certificate message dytallix-message derives from the fixture, as the member must."""
    p = subprocess.run([str(CLI), "dytallix-message", "--chain-id", TOWER_CHAIN,
                        "--epoch", str(epoch), "--height", str(height),
                        "--header", str(FIXTURES / f"{name}-header.json"),
                        "--block", str(FIXTURES / f"{name}-block.json"),
                        "--validators", str(FIXTURES / f"{name}-validators.json")],
                       capture_output=True, text=True)
    if p.returncode == 2 and "dytallix" in p.stderr:
        raise AssertionError(f"{CLI} has no dytallix-message (build with --features dytallix): "
                             f"{p.stderr.strip()}")
    assert p.returncode == 0, p.stdout + p.stderr
    return json.loads(p.stdout)


class DytallixMember:
    """setUp and helpers for a keyed member (finality "dytallix", certificate v2, epoch 0)
    checking epoch 1's checkpoint at HEIGHT = EPOCH_LENGTH on a StubNode serving NAME."""

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.expected = cli_message(self.NAME, 1, self.HEIGHT)
        self.tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False,
                      "epoch_length": self.EPOCH_LENGTH, "key_id_hex": "",
                      "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        self.keys = {"current_key_id_hex": "", "current_effective_epoch": 0, "floor_epoch": 0,
                     "pending": None, "max_key_age_epochs": 4}
        self.node = StubNode(self.NAME, self.HEIGHT, self.tower, self.keys)
        self.m = make_member(self.dir.name, 0, [1, 1, 1, 1], 4, roster=True, finality="dytallix",
                             certificate_version=2, chain_id=TOWER_CHAIN, rpc=self.node.url,
                             latagg_checkpoint=str(CLI), epoch_length=self.EPOCH_LENGTH,
                             validator_address=fixture_address(self.NAME))
        self.m.epoch_dir(0).mkdir(parents=True)
        state = self.m.load(0)
        state.update(stage="keyed", rho="00" * 32, t=[0] * (R.N * R.K),
                     seat_vector=fixture_seat_vector(self.NAME, self.HEIGHT))
        self.m.save(state)
        self.mine = hashlib.sha3_256(self.m.key(state)["public_key"]).hexdigest()
        self.tower["key_id_hex"] = self.keys["current_key_id_hex"] = self.mine

    def tearDown(self):
        self.node.close()
        self.dir.cleanup()

    def request(self, **change):
        e = self.expected
        return {"type": "checkpoint", "epoch": 1, "height": self.HEIGHT,
                "block_hash": e["block_hash"], "digest": e["vote_root"], "message": e["message"],
                **change}

    def check(self, request, rid="r1"):
        return self.m.check({"epoch": 0, "request_id": rid, "request": request})


@unittest.skipUnless(CLI.exists(), f"{CLI} not built (cargo build --all-features --bins)")
class DytallixFinalityTest(DytallixMember, unittest.TestCase):
    """A member with finality "dytallix" and certificate v2 derives the tower certificate
    message from its own node (block h, block h+1, validators h, status, /tower/status)
    and signs only a request that matches it."""

    NAME, HEIGHT, EPOCH_LENGTH = "h3", 3, 3  # epoch 1; h4 supplies block h+2 (P2-R69)

    def test_mu_is_derived_here_whatever_the_request_carries(self):
        # member-side duty (route note P10'): mu comes from this member's own message and tr;
        # a mu, message or tr the coordinator puts in the request is not used
        req = self.request()
        req.update({"mu": "00" * 64, "tr": "11" * 64})
        self.check(req)
        state = self.m.load(0)
        mu = R.message_representative(self.m.key(state)["tr"], bytes.fromhex(self.expected["message"]))
        self.assertEqual(state["requests"]["r1"]["mu"], mu.hex())

    def test_accepts_the_message_its_own_node_certifies(self):
        reply = self.check(self.request())
        self.assertEqual(reply["message"], self.expected["message"])
        self.assertEqual(reply["vote_root"], self.expected["vote_root"])
        state = self.m.load(0)
        tr = self.m.key(state)["tr"]
        mu = R.message_representative(tr, bytes.fromhex(self.expected["message"]))
        self.assertEqual(state["requests"]["r1"]["mu"], mu.hex())
        # what submit rebuilds the certificate from, as this member derived it
        self.assertEqual(state["requests"]["r1"]["tower"], {
            "epoch": 1, "height": self.HEIGHT, "block_hash": self.expected["block_hash"],
            "digest": self.expected["vote_root"]})
        # the whole set in one page, asked for explicitly (the default page is 30); the set
        # at h+1 too, for block h+2's LastCommit (P2-R69)
        pages = [q for path, q in self.node.seen if path == "/validators"]
        self.assertEqual(pages, [{"height": str(h), "page": "1", "per_page": "100"}
                                 for h in (self.HEIGHT, self.HEIGHT + 1)])
        # the node data it derived the message from is kept for openings
        votes = self.m.epoch_dir(0) / "votes"
        self.assertEqual([p.name for p in votes.iterdir()], [f"height-{self.HEIGHT}"])
        self.assertEqual(sorted(p.name for p in (votes / f"height-{self.HEIGHT}").iterdir()),
                         ["block.json", "header.json", "next-block.json",
                          "next-validators.json", "validators.json"])

    def test_header_h1_is_authenticated_by_block_h2(self):
        # P2-R69: a node serving block h+1 again in place of block h+2, or no block h+2 at all,
        # cannot get header h+1 accepted
        self.node.files[("block", self.HEIGHT + 2)] = self.node.files[("block", self.HEIGHT + 1)]
        with self.assertRaisesRegex(M.Refused, r"block h\+2"):
            self.check(self.request())
        del self.node.files[("block", self.HEIGHT + 2)]
        with self.assertRaises(M.Refused):
            self.check(self.request())
        self.assertNotIn("requests", self.m.load(0))

    def test_pages_until_the_set_is_complete(self):
        self.node.page_size = 3  # 4 validators over two pages
        self.assertEqual(self.check(self.request())["message"], self.expected["message"])
        pages = [q["page"] for path, q in self.node.seen if path == "/validators"]
        self.assertEqual(pages, ["1", "2", "1", "2"])  # h, then h+1

    def test_refuses_a_request_that_differs_from_what_it_derives(self):
        flip = lambda h: ("0" if h[0] != "0" else "1") + h[1:]  # noqa: E731
        e = self.expected
        cases = {"digest": (self.request(digest=flip(e["vote_root"])), "digest"),
                 "block_hash": (self.request(block_hash=flip(e["block_hash"])), "block_hash"),
                 "message": (self.request(message=flip(e["message"])), "message"),
                 "height": (self.request(height=self.HEIGHT + 1), "height"),
                 "epoch": (self.request(epoch=2), "height"),
                 "epoch 0": (self.request(epoch=0, height=0), "epoch 0")}
        for what, (request, pattern) in cases.items():
            with self.subTest(what), self.assertRaisesRegex(M.Refused, pattern):
                self.check(request)
        self.assertNotIn("requests", self.m.load(0))
        # a refused attempt keeps no node data for openings
        self.assertEqual(list((self.m.epoch_dir(0) / "votes").iterdir()), [])

    def test_refuses_before_its_node_has_finalized_h_plus_2(self):
        self.node.latest = self.HEIGHT + 1
        with self.assertRaisesRegex(M.Refused, r"h\+2"):
            self.check(self.request())

    def test_refuses_an_epoch_already_certified(self):
        for last in (1, 2):
            self.tower["last_certified_epoch"] = last
            with self.subTest(last=last), self.assertRaisesRegex(M.Refused, "already certified"):
                self.check(self.request())

    def test_refuses_a_frozen_tower_or_another_committee_key(self):
        self.tower["frozen"] = True
        with self.assertRaisesRegex(M.Refused, "frozen"):
            self.check(self.request())
        self.tower["frozen"] = False
        self.keys["current_key_id_hex"] = "00" * 32
        with self.assertRaisesRegex(M.Refused, "committee key"):
            self.check(self.request())

    def test_follows_the_chain_key_schedule(self):
        """The key admission selects for the epoch: a pending key from its effective epoch
        on, else the current key, within max_key_age_epochs of its effective epoch."""
        other = "00" * 32
        refused = {
            "pending other key in force": (
                {"pending": {"key_id_hex": other, "effective_epoch": 1}}, "committee key"),
            "own key pending from a later epoch": (
                {"current_key_id_hex": other,
                 "pending": {"key_id_hex": self.mine, "effective_epoch": 2}}, "committee key"),
            "before the key's first epoch": ({"current_effective_epoch": 2}, "first epoch"),
            "expired": ({"max_key_age_epochs": 1}, "expired"),
            "pending a list": ({"pending": []}, "pending"),
            "age a string": ({"max_key_age_epochs": "4"}, "max_key_age_epochs"),
            "effective a float": ({"current_effective_epoch": 0.0}, "current_effective_epoch"),
            "pending effective negative": (
                {"pending": {"key_id_hex": self.mine, "effective_epoch": -1}}, "effective_epoch"),
            "no current key": ({"current_key_id_hex": None}, "committee key"),
        }
        base = dict(self.keys)
        for what, (change, pattern) in refused.items():
            self.keys.clear()
            self.keys.update({**base, **change})
            with self.subTest(what), self.assertRaisesRegex(M.Refused, pattern):
                self.check(self.request())
        accepted = {
            # during a handover the chain's current key is the outgoing one, but epoch 1
            # is the incoming (pending) key's; its age counts from its own first epoch
            "pending key in force": {"current_key_id_hex": other, "max_key_age_epochs": 1,
                                     "pending": {"key_id_hex": self.mine, "effective_epoch": 1}},
            "last epoch before expiry": {"max_key_age_epochs": 2},
            "re-anchored key at its first epoch": {"current_effective_epoch": 1},
            "own key current, other key pending later": {
                "pending": {"key_id_hex": other, "effective_epoch": 2}},
        }
        for what, change in accepted.items():
            self.keys.clear()
            self.keys.update({**base, **change})
            with self.subTest(what):
                self.assertEqual(self.check(self.request())["message"], self.expected["message"])

    def test_refuses_a_node_on_another_chain(self):
        self.node.network = "other-chain"
        with self.assertRaisesRegex(M.Refused, "chain"):
            self.check(self.request())

    def test_refuses_a_partial_validator_page(self):
        self.node.drop_validator = True  # total 4, only 3 served; page 2 is out of range
        with self.assertRaisesRegex(M.Refused, "node RPC validators"):
            self.check(self.request())
        self.node.drop_validator, self.node.page_size, self.node.ignore_page = False, 3, True
        with self.assertRaisesRegex(M.Refused, "overflows the total"):
            self.check(self.request())

    def test_each_page_check_refuses_with_its_own_reason(self):
        """Pages of 3 (4 validators over two pages), each served with HTTP 200 and one fault."""
        self.node.page_size = 3
        first = json.loads(json.dumps(self.node.validators["result"]["validators"][0]))

        def on_page_2(change):
            return lambda page, r: change(r) if page == 2 else r

        def empty(r):
            r.update(validators=[], count="0")
            return r

        def miscounted(r):
            r["count"] = "2"
            return r

        def new_total(r):
            r["total"] = "5"
            return r

        def new_height(r):
            r["block_height"] = "8"
            return r

        def repeated(r):
            r["validators"] = [first]
            return r

        def not_a_list(r):
            r["validators"] = {"0": first}
            return r

        def huge(r):
            r["total"] = "10001"
            return r

        cases = [("empty", on_page_2(empty), "page 2 is empty"),
                 ("count", on_page_2(miscounted), "reports count 2 but serves 1"),
                 ("total", on_page_2(new_total), "page 2 disagrees with page 1"),
                 ("block_height", on_page_2(new_height), "page 2 disagrees with page 1"),
                 ("repeat", on_page_2(repeated), "page 2 repeats"),
                 ("not a list", on_page_2(not_a_list), "no validator list"),
                 ("cap", lambda page, r: huge(r), "total 10001 is outside 1..10000")]
        for what, hook, pattern in cases:
            self.node.page_hook = hook
            with self.subTest(what), self.assertRaisesRegex(M.Refused, pattern):
                self.check(self.request())
        self.node.page_hook = None
        self.assertEqual(self.check(self.request())["message"], self.expected["message"])

    def test_malformed_node_replies_are_refusals(self):
        b64 = lambda obj: base64.b64encode(json.dumps(obj).encode()).decode()  # noqa: E731
        ok = StubNode.ok
        cases = {
            "status not JSON": ("status", b"<html>", "not JSON"),
            "status a list": ("status", b"[1, 2]", "not an object"),
            "status result a string": ("status", ok("up"), "result is not an object"),
            "status without node_info": ("status", ok({"sync_info": {}}), "malformed node reply"),
            "head not a number": ("status", ok({"node_info": {"network": TOWER_CHAIN},
                                                "sync_info": {"latest_block_height": "x"}}),
                                  "malformed node reply"),
            "query without response": ("abci_query", ok({}), "malformed node reply"),
            "tower not base64": ("abci_query", ok({"response": {"code": 0, "value": "%%%"}}),
                                 "malformed node reply"),
            "tower a list": ("abci_query", ok({"response": {"code": 0, "value": b64([1])}}),
                             "not a JSON object"),
            "tower length a string": ("abci_query", ok({"response": {"code": 0, "value": b64(
                {**self.tower, "epoch_length": str(self.EPOCH_LENGTH)})}}), "epoch length"),
            "tower last epoch a string": ("abci_query", ok({"response": {"code": 0, "value": b64(
                {**self.tower, "last_certified_epoch": "0"})}}), "last_certified_epoch"),
            "tower refused": ("abci_query", ok({"response": {"code": 1, "log": "tower inactive"}}),
                              "tower inactive"),
            "status nested too deep": ("status", b"[" * 100_000 + b"]" * 100_000, "not JSON"),
            "tower nested too deep": ("abci_query", ok({"response": {"code": 0, "value":
                                      base64.b64encode(b"[" * 100_000 + b"]" * 100_000).decode()}}),
                                      "malformed node reply"),
            "block not JSON": ("block", b"\x00\x01", "not JSON"),
            "validators a number": ("validators", ok(7), "result is not an object"),
            "validators without total": ("validators", ok({"validators": [{}]}),
                                         "malformed node reply"),
        }
        for what, (method, body, pattern) in cases.items():
            self.node.raw = {method: body}
            with self.subTest(what), self.assertRaisesRegex(M.Refused, pattern):
                self.check(self.request())
        # a validator entry without an address
        self.node.raw = {}
        self.node.page_hook = lambda page, r: {**r, "validators": [{"pub_key": {}}] * 4,
                                               "count": "4"}
        with self.assertRaisesRegex(M.Refused, "malformed node reply"):
            self.check(self.request())

    def test_malformed_requests_are_refusals(self):
        r = self.request()
        without = lambda f: {k: v for k, v in r.items() if k != f}  # noqa: E731
        cases = {"not an object": ([r], "not a JSON object"),
                 "no type": (without("type"), "None"),
                 "no epoch": (without("epoch"), "epoch None"),
                 "epoch a string": ({**r, "epoch": "1"}, "epoch '1'"),
                 "epoch a float": ({**r, "epoch": 1.0}, "epoch 1.0"),
                 "epoch a bool": ({**r, "epoch": True}, "epoch True"),
                 "epoch negative": ({**r, "epoch": -1}, "epoch -1"),
                 "epoch too large": ({**r, "epoch": 1 << 63}, "epoch"),
                 "no height": (without("height"), "height None"),
                 "height a string": ({**r, "height": "7"}, "height '7'"),
                 "no digest": (without("digest"), "digest is not a hex string"),
                 "block_hash a number": ({**r, "block_hash": 7}, "block_hash is not a hex string"),
                 "message a list": ({**r, "message": []}, "message is not a hex string")}
        for what, (request, pattern) in cases.items():
            with self.subTest(what), self.assertRaisesRegex(M.Refused, pattern):
                self.check(request)
        self.assertNotIn("requests", self.m.load(0))

    def test_refuses_a_chain_epoch_length_other_than_its_pin(self):
        self.tower["epoch_length"] = self.EPOCH_LENGTH * 2
        with self.assertRaisesRegex(M.Refused, f"epoch length {self.EPOCH_LENGTH * 2} is not "
                                               f"this member's pinned {self.EPOCH_LENGTH}"):
            self.check(self.request())

    def test_refuses_what_certificate_for_refuses(self):
        # node data that does not hash to header h: certificate_for's refusal carries over (a
        # public key, not a power: a power change would move seats, refused earlier as stale)
        key = self.node.validators["result"]["validators"][3]["pub_key"]
        key["value"] = ("A" if key["value"][0] != "A" else "B") + key["value"][1:]
        with self.assertRaisesRegex(M.Refused, "dytallix-message"):
            self.check(self.request())

    # --- Task 9 step 4 (P2-R70): a daemon's self-derived request, no scheduler

    def self_derived(self, **change):
        return {"type": "checkpoint", "epoch": 1, "height": self.HEIGHT, "self_derived": True, **change}

    def test_a_self_derived_request_signs_what_the_member_derives(self):
        reply = self.check(self.self_derived())
        self.assertEqual(reply["message"], self.expected["message"])
        self.assertEqual(reply["vote_root"], self.expected["vote_root"])
        record = self.m.load(0)["requests"]["r1"]
        self.assertEqual(record["tower"], {"epoch": 1, "height": self.HEIGHT,
                                           "block_hash": self.expected["block_hash"],
                                           "digest": self.expected["vote_root"]})

    def test_a_self_derived_request_carries_no_fields_of_its_own(self):
        for field in ("block_hash", "digest", "message"):
            with self.subTest(field), self.assertRaisesRegex(M.Refused, "a self-derived request carries no"):
                self.check(self.self_derived(**{field: "00" * 32}))
        with self.assertRaisesRegex(M.Refused, "self_derived"):
            self.check(self.self_derived(self_derived="yes"))
        self.assertNotIn("requests", self.m.load(0))

    def test_a_self_derived_request_keeps_every_node_check(self):
        self.tower["frozen"] = True
        with self.assertRaisesRegex(M.Refused, "frozen"):
            self.check(self.self_derived())
        self.tower["frozen"] = False
        with self.assertRaisesRegex(M.Refused, f"height 8 is not epoch 1's height {self.HEIGHT}"):
            self.check(self.self_derived(height=8))

    # --- Task 9 step 2: kept votes until h + the chain's evidence window

    def kept(self, *heights):
        for h in heights:
            d = self.m.epoch_dir(0) / "votes" / f"height-{h}"
            d.mkdir(parents=True)
            (d / "block.json").write_text("{}")

    def test_votes_kept_until_h_plus_window(self):
        self.check(self.request())  # keeps votes/height-h
        self.tower["evidence_horizon_blocks"] = 10
        self.node.latest = self.HEIGHT + 10  # head = h + window: still inside
        self.assertEqual(self.m.prune({"epoch": 0})["pruned"], [])
        self.assertTrue((self.m.epoch_dir(0) / "votes" / f"height-{self.HEIGHT}" / "block.json").exists())
        self.tower["evidence_horizon_blocks"] = None  # no horizon on this chain: keep everything
        self.node.latest = 10 ** 6
        self.assertEqual(self.m.prune({"epoch": 0})["pruned"], [])
        self.assertTrue((self.m.epoch_dir(0) / "votes" / f"height-{self.HEIGHT}").exists())

    def test_votes_pruned_after_window(self):
        self.assertIn("prune", M.COMMANDS)
        self.kept(7, 14, 21)
        self.tower["evidence_horizon_blocks"] = 10
        self.node.latest = 25  # 7 + 10 < 25 and 14 + 10 < 25; 21 + 10 >= 25
        reply = self.m.prune({"epoch": 0})
        self.assertEqual(reply["pruned"], [7, 14])
        left = sorted(d.name for d in (self.m.epoch_dir(0) / "votes").iterdir())
        self.assertEqual(left, ["height-21"])

    def test_prune_fails_closed_on_a_bad_node(self):
        self.kept(7)
        for window in ("10", -1, 1.5):
            self.tower["evidence_horizon_blocks"] = window
            with self.subTest(window), self.assertRaisesRegex(M.Refused, "evidence_horizon_blocks"):
                self.m.prune({"epoch": 0})
        self.tower["evidence_horizon_blocks"] = 10
        self.node.close()
        with self.assertRaisesRegex(M.Refused, "node RPC"):
            self.m.prune({"epoch": 0})
        self.assertTrue((self.m.epoch_dir(0) / "votes" / "height-7").exists())

    # --- Task 7 step 2 (P2-R66): never certify with stale seats

    def stored_seats(self, seats):
        state = self.m.load(0)
        state["seat_vector"] = {**state["seat_vector"], "seats": seats}
        self.m.save(state)

    def test_checkpoint_refused_when_seat_vector_at_h_differs_from_the_committee(self):
        seats = fixture_seat_vector(self.NAME, self.HEIGHT)["seats"]
        for what, changed in (("a count", [[seats[0][0], 2]] + seats[1:]),
                              ("a validator that left", seats + [["%040X" % 1, 1]]),
                              ("a validator that joined", seats[:3]),
                              ("the order", seats[1:] + seats[:1])):
            self.stored_seats(changed)
            with self.subTest(what), self.assertRaisesRegex(M.Refused, "stale seats.*a handover"):
                self.check(self.request())
            self.assertNotIn("requests", self.m.load(0))

    def test_checkpoint_refused_without_a_stored_seat_vector(self):
        state = self.m.load(0)
        del state["seat_vector"]
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "no seat vector from chain state"):
            self.check(self.request())

    def test_seats_and_votes_come_from_one_validators_read(self):
        self.check(self.request())
        self.assertEqual(sum(1 for path, q in self.node.seen
                             if path == "/validators" and q["height"] == str(self.HEIGHT)), 1)

    def test_key_ids_from_the_node_are_compared_lowercase(self):
        self.keys["current_key_id_hex"] = self.mine.upper()
        self.check(self.request())
        self.keys["pending"] = {"key_id_hex": self.mine.upper(), "effective_epoch": 1}
        self.keys["current_key_id_hex"] = "ee" * 32
        self.check(self.request(), rid="r2")

    def test_legacy_rotation_request_is_refused_under_dytallix_finality(self):
        """Replaces test_rotation_is_not_signed_under_dytallix_finality (Task 6 signs dytallix
        rotations): the legacy cometbft/v2 shape is still refused, and is never built through
        rotation-message: it has no effective_epoch."""
        with self.assertRaisesRegex(M.Refused, "effective_epoch None"):
            self.check({"type": "rotation", "new_public_key": "00", "new_validator_set_hash": "00"})
        with self.assertRaisesRegex(M.Refused, "'conflict' requests are not signed"):
            self.check({"type": "conflict"})
        self.assertNotIn("requests", self.m.load(0))


def blank_commit_entry(body, index):
    """A block body whose LastCommit has entry `index` absent, as CometBFT serves one
    (block_id_flag 1, no address, zero time, no signature). No signature is made up: a vote
    is only taken away."""
    block = json.loads(body)
    sig = block["result"]["block"]["last_commit"]["signatures"][index]
    sig.update(block_id_flag=1, validator_address="", timestamp="0001-01-01T00:00:00Z", signature=None)
    return json.dumps(block).encode()


@unittest.skipUnless(CLI.exists(), f"{CLI} not built (cargo build --all-features --bins)")
class DytallixAbsentSignerTest(DytallixMember, unittest.TestCase):
    """P2-R69 follow-up: the member path with an absent signer. h7 (absent signer, round 1, in
    block h+1's LastCommit) has no block h+2, and none can be made without forging header
    h+1's signatures, so h7 stays covered by the Rust tests (certificate_for without `next`).
    Here block h+2's LastCommit (h4-block) has entry 2 absent, the entry h7's commit lacks:
    3 of 4 equal powers is still > 2/3, and R does not depend on block h+2."""

    NAME, HEIGHT, EPOCH_LENGTH = "h3", 3, 3
    ABSENT = 2

    def setUp(self):
        super().setUp()
        h2 = ("block", self.HEIGHT + 2)
        self.node.files[h2] = blank_commit_entry(self.node.files[h2], self.ABSENT)

    def test_accepts_with_an_absent_signer_in_block_h2(self):
        self.assertEqual(self.check(self.request())["message"], self.expected["message"])
        kept = self.m.epoch_dir(0) / "votes" / f"height-{self.HEIGHT}" / "next-block.json"
        self.assertEqual(kept.read_bytes(), self.node.files[("block", self.HEIGHT + 2)])

    def test_refuses_an_absent_entry_that_keeps_its_signature(self):
        h2 = ("block", self.HEIGHT + 2)
        block = json.loads(self.node.files[h2])
        original = json.loads((FIXTURES / "h4-block.json").read_text())
        sig = block["result"]["block"]["last_commit"]["signatures"][self.ABSENT]
        sig["signature"] = original["result"]["block"]["last_commit"]["signatures"][self.ABSENT]["signature"]
        self.node.files[h2] = json.dumps(block).encode()
        with self.assertRaisesRegex(M.Refused, "--next-block: .*absent entries carry no"):
            self.check(self.request())
        self.assertNotIn("requests", self.m.load(0))

    def test_refuses_two_absent_signers_in_block_h2(self):
        h2 = ("block", self.HEIGHT + 2)
        self.node.files[h2] = blank_commit_entry(self.node.files[h2], 0)  # 2 of 4: not > 2/3
        with self.assertRaisesRegex(M.Refused, r"block h\+2"):
            self.check(self.request())
        self.assertNotIn("requests", self.m.load(0))


@unittest.skipUnless(CLI.exists(), f"{CLI} not built (cargo build --all-features --bins)")
class DytallixGateCaptureTest(DytallixMember, unittest.TestCase):
    """The member path on the gate48 devnet capture (final/h24172, with its own block h+2 and
    set h+1 files, -next-block / -next-validators): four validators of power 100."""

    NAME, HEIGHT, EPOCH_LENGTH = FINAL_H24172, 24172, 24172

    def test_accepts_the_message_its_own_node_certifies(self):
        self.assertEqual(self.check(self.request())["message"], self.expected["message"])
        pages = [q["height"] for path, q in self.node.seen if path == "/validators"]
        self.assertEqual(pages, [str(self.HEIGHT), str(self.HEIGHT + 1)])
        kept = self.m.epoch_dir(0) / "votes" / f"height-{self.HEIGHT}"
        for name, fixture in (("next-block.json", "-next-block.json"),
                              ("block.json", "-block.json"), ("header.json", "-header.json")):
            self.assertEqual((kept / name).read_bytes(), (FIXTURES / f"{self.NAME}{fixture}").read_bytes())

    def test_refuses_block_h1_served_as_block_h2(self):
        self.node.files[("block", self.HEIGHT + 2)] = self.node.files[("block", self.HEIGHT + 1)]
        with self.assertRaisesRegex(M.Refused, r"block h\+2"):
            self.check(self.request())


def rotation_cli_message(chain_id, effective_epoch, new_key_hex):
    p = subprocess.run([str(CLI), "dytallix-rotation-message", "--chain-id", chain_id,
                        "--effective-epoch", str(effective_epoch), "--new-key", new_key_hex],
                       capture_output=True, text=True)
    assert p.returncode == 0, p.stdout + p.stderr
    return json.loads(p.stdout)["message"]


def tree_digest(root):
    """Every file under root, path -> sha256: a refusal must leave it unchanged."""
    root = pathlib.Path(root)
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob("*")) if p.is_file() and p.name != ".lock"} | \
        {str(p.relative_to(root)) + "/": "" for p in sorted(root.rglob("*")) if p.is_dir()}


@unittest.skipUnless(CLI.exists(), f"{CLI} not built (cargo build --all-features --bins)")
class DytallixRotationTest(unittest.TestCase):
    """Plan 2 Task 6 steps 3-4: under dytallix finality a member signs committee-rotation/v1
    with its outgoing (signing-state) key, only to the key from its own incoming keygen
    (P2-R39, P2-R40), inside admit_rotation's window read from its own node:
    floor = max(/tower/status last_certified_epoch or 0, current_effective_epoch) <
    effective_epoch <= current_effective_epoch + max_key_age_epochs, no pending key, the
    chain's current key is this one, not frozen. One rotation per outgoing key."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.tower = {"certified_height": 35, "last_certified_epoch": 5, "frozen": False,
                      "epoch_length": self.EPOCH_LENGTH, "key_id_hex": "",
                      "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        self.keys = {"current_key_id_hex": "", "current_effective_epoch": 2, "floor_epoch": 0,
                     "pending": None, "max_key_age_epochs": 4}
        self.node = StubNode(self.NAME, self.HEIGHT, self.tower, self.keys)
        self.m = make_member(self.dir.name, 0, [1, 1, 1, 1], 4, roster=True, finality="dytallix",
                             certificate_version=2, chain_id=TOWER_CHAIN, rpc=self.node.url,
                             latagg_checkpoint=str(CLI), epoch_length=self.EPOCH_LENGTH,
                             rotation_key_source="own-keygen", validator_address=fixture_address(self.NAME))
        k = R.keygen_from_seed(bytes(range(32)))  # the outgoing key, a real one: it signs below
        self.key = k
        self.keyed(0, k["rho"].hex(),
                   [(k["t1"][i][j] * (1 << R.D) + k["t0"][i][j]) % R.Q for i in range(R.K) for j in range(R.N)])
        self.incoming_pk = self.keyed(1, "11" * 32, [0] * (R.N * R.K))
        self.mine = hashlib.sha3_256(k["public_key"]).hexdigest()
        self.tower["key_id_hex"] = self.keys["current_key_id_hex"] = self.mine

    def keyed(self, epoch, rho, t, stage="keyed"):
        self.m.epoch_dir(epoch).mkdir(parents=True, exist_ok=True)
        state = self.m.load(epoch)
        state.update(stage=stage, rho=rho, t=t, seat_vector=fixture_seat_vector(self.NAME, self.HEIGHT))
        self.m.save(state)
        return self.m.key(state)["public_key"]

    def tearDown(self):
        self.node.close()
        self.dir.cleanup()

    def request(self, index=None, **change):
        """The rotation request; the incoming key (MPC epoch 1) is recorded as set up for
        `index` (default: the request's effective epoch), as the ledger leaves it (Rule rot)."""
        request = {"type": "rotation", "effective_epoch": 6, "new_public_key": self.incoming_pk.hex(),
                   "incoming_epoch": 1, **change}
        if self.m.epoch_dir(1).joinpath("state.json").exists():
            state = self.m.load(1)
            state["key_index"] = request["effective_epoch"] if index is None else index
            state["key_setup"] = {"runs_used": 1, "outcome": "adopted", "discarded": [], "run_id": "ab" * 32}
            self.m.save(state)
        return request

    def check(self, request, rid="rot"):
        return self.m.check({"epoch": 0, "request_id": rid, "request": request})

    def test_refuses_a_key_set_up_for_another_index(self):
        """Rule rot (W_adm = 1): the new key must come from a run for exactly this index."""
        self.refused(self.request(index=7), "set up for index 7, not effective epoch 6")
        self.refused(self.request(index=5), "set up for index 5, not effective epoch 6")

    def test_refuses_a_key_with_no_run_id(self):
        request = self.request()
        state = self.m.load(1)
        del state["key_setup"]["run_id"]
        self.m.save(state)
        self.refused(request, "no recorded run id")

    def refused(self, request, pattern):
        before = tree_digest(self.m.state_root)
        with self.assertRaisesRegex(M.Refused, pattern):
            self.check(request)
        self.assertEqual(tree_digest(self.m.state_root), before, "a refused request stored something")

    def test_accepts_the_baseline_and_signs_the_cli_message(self):
        reply = self.check(self.request())
        expected = rotation_cli_message(TOWER_CHAIN, 6, self.incoming_pk.hex())
        self.assertEqual(reply["message"], expected)
        state = self.m.load(0)
        record = state["requests"]["rot"]
        self.assertEqual(record["type"], "rotation")
        self.assertEqual(record["mu"], R.message_representative(
            self.m.key(state)["tr"], bytes.fromhex(expected)).hex())
        self.assertEqual(record["rotation"], {"effective_epoch": 6, "new_public_key": self.incoming_pk.hex()})
        self.assertEqual(state["rotation"], record["rotation"])

    def test_refuses_a_frozen_tower(self):
        self.tower["frozen"] = True
        self.refused(self.request(), "the tower is frozen")

    def test_refuses_when_the_chains_current_key_is_not_this_one(self):
        self.keys["current_key_id_hex"] = "ee" * 32
        self.refused(self.request(), "current committee key e+ is not this signing key")

    def test_refuses_when_a_key_is_pending(self):
        self.keys["pending"] = {"key_id_hex": "dd" * 32, "effective_epoch": 6}
        self.refused(self.request(), "already has a pending key")

    def test_refuses_the_floor_itself(self):
        self.refused(self.request(effective_epoch=5), "effective epoch 5 is at or below the floor 5")

    def test_refuses_above_the_ceiling(self):
        self.refused(self.request(effective_epoch=7), "effective epoch 7 is above the ceiling 6")

    def test_floor_is_current_effective_when_larger(self):
        self.tower["last_certified_epoch"], self.keys["current_effective_epoch"] = 1, 5
        self.refused(self.request(effective_epoch=5), "at or below the floor 5")
        self.check(self.request(effective_epoch=6))

    def test_floor_with_nothing_certified_is_current_effective(self):
        self.tower["last_certified_epoch"] = None
        self.refused(self.request(effective_epoch=2), "at or below the floor 2")
        self.check(self.request(effective_epoch=3))

    def test_epoch_0_is_never_a_target(self):
        self.tower["last_certified_epoch"], self.keys["current_effective_epoch"] = None, 0
        self.refused(self.request(effective_epoch=0), "at or below the floor 0")

    def test_uses_last_certified_not_the_reanchor_floor_epoch(self):
        self.keys["floor_epoch"] = 9
        self.check(self.request())

    def test_refuses_the_current_key_as_the_new_key(self):
        # the incoming state holds the outgoing key itself
        state = self.m.load(0)
        self.keyed(1, state["rho"], state["t"])
        self.refused(self.request(new_public_key=self.key["public_key"].hex()),
                     "new key is the chain's current key")

    def test_refuses_the_pending_key_as_the_new_key(self):
        self.keys["pending"] = {"key_id_hex": hashlib.sha3_256(self.incoming_pk).hexdigest(),
                                "effective_epoch": 6}
        self.refused(self.request(), "new key is the chain's pending key")

    def test_refuses_a_key_not_from_its_own_incoming_keygen(self):
        other = R.keygen_from_seed(bytes([9]) * 32)["public_key"]
        self.refused(self.request(new_public_key=other.hex()),
                     "not this member's own incoming key from MPC epoch 1")

    def test_refuses_an_incoming_epoch_it_holds_no_state_for(self):
        self.refused(self.request(incoming_epoch=2), "incoming MPC epoch 2 has no state")
        self.assertFalse(self.m.epoch_dir(2).exists())

    def test_refuses_the_signing_epoch_as_the_incoming_one(self):
        self.refused(self.request(incoming_epoch=0), "incoming MPC epoch 0 is the signing epoch")

    def test_refuses_an_unfinished_incoming_keygen(self):
        for stage in ("coined", "scrubbed"):
            state = self.m.load(1)
            state["stage"] = stage
            self.m.save(state)
            with self.subTest(stage):
                self.refused(self.request(), f"keygen has not finished \\(stage {stage}\\)")

    def test_refuses_without_a_known_key_source(self):
        # at start (P2-R39, accepted 2026-11-12; incoming-quorum since P2-R67) ...
        cfg = json.loads(self.m.config_path.read_text())
        for value in (None, "other"):
            cfg["rotation_key_source"] = value
            self.m.config_path.write_text(json.dumps(cfg))
            with self.subTest(value), self.assertRaisesRegex(ValueError, "rotation_key_source"):
                M.Member(self.m.config_path)
        # ... and per request
        self.m.cfg["rotation_key_source"] = "other"
        self.refused(self.request(), "rotation_key_source")
        # an incoming-quorum member does not take an own-keygen request (no authorisations)
        self.m.cfg["rotation_key_source"] = "incoming-quorum"
        self.refused(self.request(), "seats_height")

    def test_refuses_an_incoming_epoch_below_the_signing_epoch(self):
        state = self.m.load(0)
        self.m.epoch_dir(3).mkdir()
        self.m.save({**state, "epoch": 3})
        request = self.request()
        before = tree_digest(self.m.state_root)
        with self.assertRaisesRegex(M.Refused, "incoming MPC epoch 1 is before the signing epoch 3"):
            self.m.check({"epoch": 3, "request_id": "rot", "request": request})
        self.assertEqual(tree_digest(self.m.state_root), before)

    def test_node_key_ids_are_compared_lowercase(self):
        self.keys["current_key_id_hex"] = self.mine.upper()
        self.check(self.request())
        self.keys["pending"] = {"key_id_hex": hashlib.sha3_256(self.incoming_pk).hexdigest().upper(),
                                "effective_epoch": 6}
        self.refused(self.request(), "new key is the chain's pending key")

    def test_refuses_a_node_on_another_chain(self):
        self.node.network = "other-chain"
        self.refused(self.request(), "the node is on chain 'other-chain'")

    def test_refuses_what_the_message_cli_refuses(self):
        # a chain id over u16 (on this member and its node): only the CLI can say no
        long = "c" * 65_536
        cfg = json.loads(self.m.config_path.read_text())
        cfg["chain_id"] = self.node.network = long
        self.m.config_path.write_text(json.dumps(cfg))
        self.m = M.Member(self.m.config_path)
        self.refused(self.request(), "dytallix-rotation-message refused")

    def test_malformed_requests_are_refusals(self):
        r = self.request()
        without = lambda f: {k: v for k, v in r.items() if k != f}  # noqa: E731
        cases = {"not an object": ([r], "not a JSON object"),
                 "no effective_epoch": (without("effective_epoch"), "effective_epoch None"),
                 "effective_epoch a bool": ({**r, "effective_epoch": True}, "effective_epoch True"),
                 "effective_epoch a float": ({**r, "effective_epoch": 6.0}, "effective_epoch 6.0"),
                 "effective_epoch negative": ({**r, "effective_epoch": -1}, "effective_epoch -1"),
                 "effective_epoch 2^63": ({**r, "effective_epoch": 1 << 63}, "effective_epoch"),
                 "no incoming_epoch": (without("incoming_epoch"), "incoming_epoch None"),
                 "incoming_epoch a string": ({**r, "incoming_epoch": "1"}, "incoming_epoch '1'"),
                 "no new key": (without("new_public_key"), "new_public_key is not 1,952 bytes of hex"),
                 "new key not hex": ({**r, "new_public_key": "zz" * 1952}, "new_public_key is not"),
                 "new key short": ({**r, "new_public_key": "00" * 1951}, "new_public_key is not"),
                 "new key a list": ({**r, "new_public_key": [0]}, "new_public_key is not")}
        for what, (request, pattern) in cases.items():
            with self.subTest(what):
                self.refused(request, pattern)

    def test_request_nested_too_deep_is_a_json_error(self):
        nested = '{"epoch": 0, "request_id": "rot", "request": {"type": "rotation", "new_public_key": ' \
            + "[" * 100_000 + "]" * 100_000 + "}}"
        before = tree_digest(self.m.state_root)
        p = subprocess.run([sys.executable, str(SCRIPTS / "member.py"), "--config", str(self.m.config_path),
                            "check"], input=nested, capture_output=True, text=True)
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn("RecursionError", json.loads(p.stdout)["error"])
        self.assertEqual(tree_digest(self.m.state_root), before)

    def test_tower_keys_absent_fails_closed(self):
        self.node.keys = None  # the stub then answers /tower/keys with an RPC error
        self.refused(self.request(), "unexpected query")

    def test_malformed_tower_replies_are_refusals(self):
        cases = {"keys without max_key_age_epochs": (self.keys, "max_key_age_epochs", None, "malformed node reply"),
                 "current_effective a string": (self.keys, "current_effective_epoch", "2", "current_effective_epoch '2'"),
                 "max age a float": (self.keys, "max_key_age_epochs", 4.0, "max_key_age_epochs 4.0"),
                 "pending a list": (self.keys, "pending", [], "pending \\[\\] is not an object"),
                 "last certified a string": (self.tower, "last_certified_epoch", "5", "last_certified_epoch '5'"),
                 "frozen missing": (self.tower, "frozen", None, "malformed node reply")}
        for what, (served, field, value, pattern) in cases.items():
            saved = served[field]
            if value is None and field in ("max_key_age_epochs", "frozen"):
                del served[field]
            else:
                served[field] = value
            with self.subTest(what):
                self.refused(self.request(), pattern)
            served[field] = saved

    # --- step 4: one rotation per outgoing key

    def test_same_request_rechecked_after_an_abort_is_accepted(self):
        self.check(self.request())
        state = self.m.load(0)
        state["pending"] = {"request_id": "rot", "c_tildes": ["00" * 48]}  # an aborted try
        self.m.save(state)
        self.check(self.request())
        self.assertNotIn("pending", self.m.load(0))
        self.check(self.request(), rid="rot-again")  # a new request id, same rotation

    def test_same_key_at_another_epoch_is_refused(self):
        self.check(self.request())
        self.tower["last_certified_epoch"] = 4  # 5 is inside the window now
        self.refused(self.request(effective_epoch=5), "already checked a rotation")

    def test_another_key_at_the_same_epoch_is_refused(self):
        self.check(self.request())
        other = self.keyed(2, "22" * 32, [0] * (R.N * R.K))
        self.refused(self.request(new_public_key=other.hex(), incoming_epoch=2), "already checked a rotation")

    def test_the_record_survives_a_restart(self):
        self.check(self.request())
        self.m = M.Member(self.m.config_path)
        self.tower["last_certified_epoch"] = 4
        self.refused(self.request(effective_epoch=5), "already checked a rotation")

    def test_a_checkpoint_is_unaffected_by_a_checked_rotation(self):
        self.check(self.request())
        self.tower["last_certified_epoch"], self.keys["current_effective_epoch"] = None, 0
        expected = cli_message(self.NAME, 1, self.HEIGHT)
        reply = self.check({"type": "checkpoint", "epoch": 1, "height": self.HEIGHT,
                            "block_hash": expected["block_hash"], "digest": expected["vote_root"]}, rid="cp")
        self.assertEqual(reply["message"], expected["message"])

    def phase_a(self, rid, slot, byte=1):
        state = self.m.load(0)
        state["compiled"] = {self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        self.m.save(state)
        out_a = "".join(f"ctilde_byte {byte}\n" for _ in range(R.CTILDE_BYTES))
        launched = ([(out_a, "")] * len(self.m.parties), [0] * len(self.m.parties), 0.1)
        with mock.patch.object(self.m, "launch", return_value=launched):
            return self.m.run({"epoch": 0, "phase": "a", "slot": slot, "request_id": rid})

    def test_a_stale_pending_phase_a_is_dropped_by_the_next_phase_a(self):
        """Whole-branch review (Critical): a member killed during phase b keeps its pending phase a.
        The next phase a, for another request or the same one, drops it like an aborted attempt
        (its masks are never reused, z never opened) instead of refusing every later epoch."""
        self.check(self.request())  # the rotation "rot"
        self.phase_a("rot", 10)
        self.assertEqual(self.m.load(0)["pending"]["request_id"], "rot")
        self.checkpoint("cp")
        self.phase_a("cp", 12)  # another request: no "a phase a is pending" refusal
        self.assertEqual(self.m.load(0)["pending"]["request_id"], "cp")
        self.phase_a("cp", 14, byte=2)  # the same request again: a fresh attempt
        pending = self.m.load(0)["pending"]
        self.assertEqual((pending["request_id"], pending["c_tildes"][0][:2]), ("cp", "02"))
        self.assertEqual(self.m.load(0)["requests"]["cp"]["attempts"], 2)  # each opened phase a counts

    def test_the_attempt_cap_per_mu_refuses_before_any_party_starts(self):
        # member-side duty (route note P10', A_all <= kappa_max Q_S): a phase a that would take
        # this mu past kappa_max refuses without launching, and the count survives a re-check
        self.m.kappa_max = 2 * self.m.attempts_per_window
        self.checkpoint("cp")
        self.phase_a("cp", 10)
        self.checkpoint("cp")  # a re-check after an abort keeps the mu's count
        self.phase_a("cp", 12)
        mu = self.m.load(0)["requests"]["cp"]["mu"]
        self.assertEqual(self.m.load(0)["budget"][mu]["attempts_used"], self.m.kappa_max)
        with mock.patch.object(self.m, "launch") as launched:
            with self.assertRaisesRegex(M.Refused, "attempt cap for this mu"):
                self.m.run({"epoch": 0, "phase": "a", "slot": 14, "request_id": "cp"})
            launched.assert_not_called()
        self.assertEqual(self.m.load(0)["budget"][mu]["attempts_used"], self.m.kappa_max)

    def test_the_lifetime_attempt_cap_per_key_refuses_across_mus(self):
        # A_tot <= a_max (route note, eps_MPC): attempts under one key are counted across every
        # mu, so fresh messages do not reset the count; refused before any party starts
        self.m.a_max = 2 * self.m.attempts_per_window
        self.checkpoint("cp")
        self.phase_a("cp", 10)
        self.checkpoint("cp")
        self.phase_a("cp", 12)
        self.assertEqual(self.m.load(0)["attempts_total"], self.m.a_max)
        state = self.m.load(0)
        state["budget"] = {}  # even with every per-mu count reset, the key's total stands
        self.m.save(state)
        self.checkpoint("cp")
        with mock.patch.object(self.m, "launch") as launched:
            with self.assertRaisesRegex(M.Refused, "lifetime attempt cap for this key"):
                self.m.run({"epoch": 0, "phase": "a", "slot": 14, "request_id": "cp"})
            launched.assert_not_called()
        self.assertEqual(self.m.load(0)["attempts_total"], self.m.a_max)

    def sign(self, rid):
        """Phase a then phase b on this member with the MPC mocked: the parties open the c~ and
        (z, h) of an accepted attempt by the real outgoing key over the request's message."""
        state = self.m.load(0)
        state["compiled"] = {self.m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        self.m.save(state)
        mu = bytes.fromhex(state["requests"][rid]["mu"])
        rho_pp = R.shake256(self.key["k_seed"] + bytes(32) + mu, 64)
        kappa = 0
        while True:
            result = R.attempt(self.key, mu, R.expand_mask(rho_pp, kappa))
            if result["accept"]:
                break
            kappa += R.L
        out_a = "".join(f"ctilde_byte {b}\n" for b in result["c_tilde"])
        flat_z = [c for poly in result["z"] for c in poly]
        flat_h = [int(b) for poly in result["h"] for b in poly]
        out_b = f"accept 1\nz [{', '.join(map(str, flat_z))}]\nh [{', '.join(map(str, flat_h))}]\n"
        replies = []
        for slot, (phase, out) in enumerate((("a", out_a), ("b", out_b))):
            launched = ([(out, "")] * len(self.m.parties), [0] * len(self.m.parties), 0.1)
            with mock.patch.object(self.m, "launch", return_value=launched):
                replies.append(self.m.run({"epoch": 0, "phase": phase, "slot": slot, "request_id": rid}))
        return replies[-1]

    def checkpoint(self, rid="cp"):
        self.tower["last_certified_epoch"], self.keys["current_effective_epoch"] = None, 0
        expected = cli_message(self.NAME, 1, self.HEIGHT)
        return self.check({"type": "checkpoint", "epoch": 1, "height": self.HEIGHT,
                           "block_hash": expected["block_hash"], "digest": expected["vote_root"]}, rid=rid)

    def test_signed_rotation_keeps_certifying_epochs_before_effective(self):
        """P2-R48 (accepted 2026-11-12): after a signed rotation the outgoing key still certifies
        tower epochs < effective_epoch (6 here; the checkpoint is epoch 1)."""
        message = bytes.fromhex(self.check(self.request())["message"])
        reply = self.sign("rot")
        self.assertTrue(reply["accepted"])
        self.assertTrue(R.verify(self.key["public_key"], message, bytes.fromhex(reply["signature"])))
        cp = bytes.fromhex(self.checkpoint()["message"])
        reply = self.sign("cp")
        self.assertTrue(reply["accepted"])
        self.assertTrue(R.verify(self.key["public_key"], cp, bytes.fromhex(reply["signature"])))

    def test_signed_rotation_refuses_checkpoints_from_effective_epoch(self):
        """P2-R48: tower epochs >= effective_epoch belong to the new key, at check and at phase a
        (a checkpoint checked before the rotation was signed)."""
        self.tower["last_certified_epoch"], self.keys["current_effective_epoch"] = None, 0
        self.check(self.request(effective_epoch=1))
        self.checkpoint()  # epoch 1, checked while the rotation is unsigned
        self.sign("rot")
        with self.assertRaisesRegex(M.Refused, "tower epoch 1 is at or after the signed rotation's effective epoch 1"):
            self.m.run({"epoch": 0, "phase": "a", "slot": 5, "request_id": "cp"})
        with self.assertRaisesRegex(M.Refused, "tower epoch 1 is at or after the signed rotation's effective epoch 1"):
            self.checkpoint("cp2")

    # --- Task 8a step 1: the start-up self-check gates serving on the node's key schedule

    def self_check(self, epoch=0):
        before = tree_digest(self.m.state_root)
        err = io.StringIO()
        try:
            with contextlib.redirect_stderr(err):
                return self.m.self_check({"epoch": epoch})
        finally:
            self.last_stderr = err.getvalue()
            self.assertEqual(tree_digest(self.m.state_root), before, "self-check stored something")

    def test_self_check_serves_on_matching_key(self):
        self.assertIn("self-check", M.COMMANDS)
        self.assertEqual(self.self_check(0), {"serve": True, "key": "current", "key_id_hex": self.mine})
        self.keys["current_key_id_hex"] = self.mine.upper()  # key ids compared lowercase (P2-R62)
        self.assertEqual(self.self_check(0)["key"], "current")
        incoming = hashlib.sha3_256(self.incoming_pk).hexdigest()
        self.keys["pending"] = {"key_id_hex": incoming.upper(), "effective_epoch": 6}
        self.assertEqual(self.self_check(1), {"serve": True, "key": "pending", "key_id_hex": incoming})

    def test_self_check_refuses_on_mismatch_logs_RECOVERY_KEY_MISMATCH(self):
        self.keys["current_key_id_hex"] = "ab" * 32
        with self.assertRaisesRegex(M.Refused, "RECOVERY_KEY_MISMATCH"):
            self.self_check(0)
        self.assertIn("RECOVERY_KEY_MISMATCH", self.last_stderr)
        # the incoming key is neither current nor pending on this node
        with self.assertRaisesRegex(M.Refused, "RECOVERY_KEY_MISMATCH"):
            self.self_check(1)

    def test_self_check_refuses_when_node_unreachable(self):
        self.node.close()
        with self.assertRaisesRegex(M.Refused, "node RPC"):
            self.self_check(0)

    def test_self_check_fails_closed_on_a_bad_node(self):
        self.node.keys = None
        with self.assertRaisesRegex(M.Refused, "unexpected query"):
            self.self_check(0)
        for keys in ({"current_key_id_hex": 7, "pending": None}, {"pending": None},
                     {"current_key_id_hex": self.mine, "pending": "x"},
                     {"current_key_id_hex": "ab" * 32, "pending": {"key_id_hex": 5}}):
            self.node.keys = keys
            with self.assertRaisesRegex(M.Refused, "malformed node reply|not an object"):
                self.self_check(0)

    def test_self_check_refuses_without_key_shares(self):
        with self.assertRaisesRegex(M.Refused, "no key shares to serve: stage 'new'"):
            self.self_check(7)
        state = self.m.load(0)
        state["stage"] = "scrubbed"
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "no key shares to serve: stage 'scrubbed'"):
            self.self_check(0)

    # --- Task 8 step 0: the member scrubs on "new key in force" only when its node shows it

    def test_status_reports_slot_rotation_and_certified(self):
        self.assertIn("status", M.COMMANDS)
        self.assertEqual(self.m.status({"epoch": 0}),
                         {"stage": "keyed", "last_slot": None, "rotation_signed": False})
        state = self.m.load(0)
        state.update(last_slot=7, rotation_signed=True)
        self.m.save(state)
        reply = self.m.status({"epoch": 0, "tower_epoch": 5})
        self.assertEqual((reply["last_slot"], reply["rotation_signed"], reply["last_certified_epoch"],
                          reply["certified"]), (7, True, 5, True))
        self.assertFalse(self.m.status({"epoch": 0, "tower_epoch": 6})["certified"])
        self.tower["last_certified_epoch"] = None
        self.assertFalse(self.m.status({"epoch": 0, "tower_epoch": 0})["certified"])
        self.tower["last_certified_epoch"] = "5"
        with self.assertRaisesRegex(M.Refused, "last_certified_epoch '5'"):
            self.m.status({"epoch": 0, "tower_epoch": 5})
        with self.assertRaisesRegex(M.Refused, "tower_epoch -1"):
            self.m.status({"epoch": 0, "tower_epoch": -1})
        self.node.raw["abci_query"] = StubNode.ok({"response": {"code": 0, "value": "%%%"}})
        with self.assertRaisesRegex(M.Refused, "malformed node reply"):
            self.m.status({"epoch": 0, "tower_epoch": 5})

    def test_scrub_when_new_key_in_force_needs_the_node_to_show_it(self):
        self.check(self.request())
        with self.assertRaisesRegex(M.Refused, "no signed rotation"):
            self.m.scrub({"epoch": 0, "when": "new_key_in_force"})
        self.sign("rot")
        with self.assertRaisesRegex(M.Refused, "not in force"):
            self.m.scrub({"epoch": 0, "when": "new_key_in_force"})  # still the old key
        self.keys["current_key_id_hex"] = hashlib.sha3_256(self.incoming_pk).hexdigest().upper()
        self.m.scrub({"epoch": 0, "when": "new_key_in_force"})
        self.assertEqual(self.m.load(0)["stage"], "scrubbed")

    def test_scrub_when_new_key_in_force_fails_closed_on_a_bad_node(self):
        self.check(self.request())
        self.sign("rot")
        self.node.keys = None
        with self.assertRaisesRegex(M.Refused, "unexpected query"):
            self.m.scrub({"epoch": 0, "when": "new_key_in_force"})
        self.node.keys = {"current_key_id_hex": 7}
        with self.assertRaisesRegex(M.Refused, "malformed node reply"):
            self.m.scrub({"epoch": 0, "when": "new_key_in_force"})
        self.assertNotEqual(self.m.load(0)["stage"], "scrubbed")

    def test_unknown_scrub_condition_is_refused(self):
        with self.assertRaisesRegex(M.Refused, "unknown scrub condition"):
            self.m.scrub({"epoch": 0, "when": "whenever"})

    def test_a_signed_rotation_is_not_rechecked(self):
        """A re-check would overwrite the record with signed False and lose the signature."""
        self.check(self.request())
        self.sign("rot")
        self.tower["last_certified_epoch"] = 5
        self.refused(self.request(), "already signed its rotation")
        self.assertTrue(self.m.load(0)["requests"]["rot"]["signed"])


class FinalityConfigTest(unittest.TestCase):
    def test_cometbft_v2_is_still_refused(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError, "certificate version 2 is built for mldsa-votes finality only"):
                make_member(d, 0, [1, 1, 1], 3, finality="cometbft", certificate_version=2)

    def test_dytallix_needs_v2(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError, "dytallix"):
                make_member(d, 0, [1, 1, 1], 3, finality="dytallix", rpc="http://127.0.0.1:1",
                            epoch_length=7)
            m = make_member(d, 0, [1, 1, 1], 3, roster=True, finality="dytallix", certificate_version=2,
                            rpc="http://127.0.0.1:1", epoch_length=7)
            self.assertEqual((m.version, m.epoch_length), (2, 7))

    def test_dytallix_needs_an_epoch_length_pin(self):
        with tempfile.TemporaryDirectory() as d:
            for extra in ({}, {"epoch_length": "7"}, {"epoch_length": 0},
                          {"epoch_length": True}, {"epoch_length": 7.0}):
                with self.subTest(extra), self.assertRaisesRegex(ValueError, "epoch_length"):
                    make_member(d, 0, [1, 1, 1], 3, finality="dytallix", certificate_version=2,
                                rpc="http://127.0.0.1:1", **extra)


class ParallelAgreementTest(unittest.TestCase):
    """S attempts per batch: members report S at enroll, and the coordinator names
    programs as they do, or refuses members that disagree."""

    def committee(self, replies):
        import members as MS
        c = MS.MemberCommittee.__new__(MS.MemberCommittee)
        c.parties, c.members, c.theta_args, c.epoch, c.debug = 7, [], [], 0, "0"
        c.seats_height = None
        c.call_all = lambda command, request: (replies if command == "enroll" else
                                               [{"manifest_sha256": "x", "peers_pinned": True}] * 3)
        return c

    def enrolled(self, parallels):
        with tempfile.TemporaryDirectory() as d:
            ms = [make_member(d, i, [3, 2, 2], 7, state=f"state-{i}", parallel=s)
                  for i, s in enumerate(parallels)]
            return [m.enroll({"epoch": 0}) for m in ms], ms

    def test_member_reports_s_and_names_match(self):
        replies, ms = self.enrolled([4, 4, 4])
        self.assertEqual({r["parallel"] for r in replies}, {4})
        c = self.committee(replies)
        c.enroll()
        self.assertEqual(c.parallel, 4)
        self.assertEqual(c.name("a"), ms[0].name("a")[0])

    def test_disagreeing_port_ranges_are_refused(self):
        import members as MS
        with tempfile.TemporaryDirectory() as d:
            ms = [make_member(d, i, [3, 2, 2], 7, state=f"state-{i}",
                              port_max=20999 if i else 20899) for i in range(3)]
            replies = [m.enroll({"epoch": 0}) for m in ms]
        with self.assertRaisesRegex(MS.MemberError, "different ranges"):
            self.committee(replies).enroll()

    def test_disagreeing_s_is_refused(self):
        import members as MS
        replies, _ = self.enrolled([4, 2, 4])
        with self.assertRaisesRegex(MS.MemberError, "different"):
            self.committee(replies).enroll()



class PortPolicyTest(unittest.TestCase):
    """Task 5 step 1: members derive their own party ports, below Linux's ephemeral range."""

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()

    def tearDown(self):
        self.dir.cleanup()

    def test_port_max_at_or_above_ephemeral_is_refused(self):
        for i, port_max in enumerate((32768, 35000)):
            m = make_member(self.dir.name, 0, [1, 1, 1], 3, port_min=28000, port_max=port_max,
                            state=f"s{i}")
            with self.assertRaisesRegex(M.Refused, "ephemeral"):
                m.enroll({"epoch": 0})
            with self.assertRaisesRegex(M.Refused, "ephemeral"):
                m.run({"epoch": 0, "phase": "coin", "slot": 0})
        with mock.patch.object(M, "local_ephemeral_range", return_value=None):
            make_member(self.dir.name, 0, [1, 1, 1], 3, port_min=28000, port_max=32767,
                        state="ok").enroll({"epoch": 0})

    def test_overlap_with_local_ephemeral_range_is_refused(self):
        # The host's range is patched so this runs everywhere, not only on Linux.
        m = make_member(self.dir.name, 0, [1, 1, 1], 3)
        with mock.patch.object(M, "local_ephemeral_range", return_value=(20500, 60999)):
            with self.assertRaisesRegex(M.Refused, "overlap this host's ephemeral range"):
                m.enroll({"epoch": 0})
        with mock.patch.object(M, "local_ephemeral_range", return_value=None):
            m.enroll({"epoch": 0})

    @unittest.skipUnless(pathlib.Path("/proc/sys/net/ipv4/ip_local_port_range").exists(),
                         "not Linux: no /proc ip_local_port_range to parse")
    def test_local_ephemeral_range_parses_the_kernel_file(self):
        lo, hi = M.local_ephemeral_range()
        self.assertLessEqual(1024, lo)
        self.assertLessEqual(lo, hi)

    def test_scrub_still_works_when_the_range_went_bad(self):
        m = make_member(self.dir.name, 0, [1, 1, 1], 3, port_min=28000, port_max=32000)
        with mock.patch.object(M, "local_ephemeral_range", return_value=None):
            m.enroll({"epoch": 0})
        cfg = json.loads(m.config_path.read_text())
        cfg["port_max"] = 40000  # the range went bad after the epoch started
        m.config_path.write_text(json.dumps(cfg))
        M.Member(m.config_path).scrub({"epoch": 0})  # builds and scrubs; enroll and run refuse

    def test_session_ports_disjoint_across_mpc_epochs(self):
        for n in (4, 15, 63, 255):
            slots = range(64)
            even = {range(b, b + n) for b in (M.session_ports(6, s, n, 28000, 32000) for s in slots)}
            odd = {range(b, b + n) for b in (M.session_ports(7, s, n, 28000, 32000) for s in slots)}
            for r in even:
                for q in odd:
                    self.assertFalse(set(r) & set(q), f"n={n}: {r} meets {q}")

    def test_session_ports_stay_inside_the_configured_range(self):
        for n in (63, 255):
            for epoch in (0, 1):
                bases = [M.session_ports(epoch, s, n, 28000, 32000) for s in range(4000)]
                self.assertTrue(all(28000 <= b and b + n - 1 <= 32000 for b in bases))
                # consecutive slots never reuse the previous run's ports
                self.assertTrue(all(a != b for a, b in zip(bases, bases[1:])))

    def test_too_small_a_range_is_refused(self):
        with self.assertRaises(ValueError):
            M.session_ports(0, 0, 63, 28000, 28200)

    def _keyed_member(self, epoch=0):
        members = [make_member(self.dir.name, i, [1, 1, 1], 3) for i in range(3)]
        manifest = manifest_of(members, epoch)
        for m in members:
            m.install_manifest({"epoch": epoch, "manifest": manifest})
        m = members[0]
        state = m.load(epoch)
        state["compiled"] = {m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")}
        m.save(state)
        return m

    def test_run_refuses_a_port_base_it_did_not_derive(self):
        for epoch in (0, 1):  # the odd MPC epoch derives from the other half of the range
            m = self._keyed_member(epoch)
            derived = M.session_ports(epoch, 3, m.n, 20000, 20999)
            other = M.session_ports(1 - epoch, 3, m.n, 20000, 20999)
            with self.assertRaisesRegex(M.Refused, "not the one this member derives"):
                m.run({"epoch": epoch, "phase": "coin", "slot": 3, "port_base": other})
            with self.assertRaisesRegex(M.Refused, "not the one this member derives"):
                m.run({"epoch": epoch, "phase": "coin", "slot": 3, "port_base": derived + 1})

    def test_a_run_records_its_slot_so_the_next_reuse_is_refused(self):
        m = self._keyed_member()
        failed = ([("", "")] * len(m.parties), [1] * len(m.parties), 0.1)
        with mock.patch.object(m, "launch", return_value=failed):
            m.run({"epoch": 0, "phase": "coin", "slot": 5})
        self.assertEqual(m.load(0)["last_slot"], 5)
        with self.assertRaisesRegex(M.Refused, "previous run"):
            m.run({"epoch": 0, "phase": "coin", "slot": 5})

    def test_every_run_logs_its_party_ports_before_launch(self):
        """Task 5 step 6 evidence: ports.log in the epoch dir names each run's port block, so the
        fleet acceptance can check it against the firewall range (fleet_acceptance.py)."""
        m = self._keyed_member()
        failed = ([("", "")] * len(m.parties), [1] * len(m.parties), 0.1)
        with mock.patch.object(m, "launch", return_value=failed):
            m.run({"epoch": 0, "phase": "coin", "slot": 5})
            m.run({"epoch": 0, "phase": "coin", "slot": 6})
        runs = [json.loads(line) for line in (m.epoch_dir(0) / "ports.log").read_text().splitlines()]
        expected = [M.session_ports(0, s, m.n, m.cfg["port_min"], m.cfg["port_max"]) for s in (5, 6)]
        self.assertEqual([(r["slot"], r["port_base"], r["n"], r["phase"]) for r in runs],
                         [(5, expected[0], m.n, "coin"), (6, expected[1], m.n, "coin")])

    def test_run_refuses_the_previous_runs_slot(self):
        m = self._keyed_member()
        state = m.load(0)
        state["last_slot"] = 3
        m.save(state)
        with self.assertRaisesRegex(M.Refused, "previous run"):
            m.run({"epoch": 0, "phase": "coin", "slot": 3})

    def test_run_needs_a_slot(self):
        m = self._keyed_member()
        with self.assertRaisesRegex(M.Refused, "slot"):
            m.run({"epoch": 0, "phase": "coin", "port_base": 20000})


class SessionTest(unittest.TestCase):
    """Task 5 step 2: every member derives the session itself; relayed entries are authenticated
    by roster-key statements (P2-R45, P2-R55); Dytallix members compile for themselves (P2-R56)."""

    POWERS = [3, 2, 2, 1]

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.members = [make_member(self.dir.name, i, self.POWERS, 8, roster=True, state=f"state-{i}")
                        for i in range(len(self.POWERS))]

    def tearDown(self):
        self.dir.cleanup()

    def test_roster_loaders_close_their_files(self):
        """Every member start and every daemon call loads the roster: an unclosed file each time
        filled the live test logs with ResourceWarnings."""
        import gc
        import warnings
        import session as SESSION
        root = pathlib.Path(self.dir.name)
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always", ResourceWarning)
            SESSION.load_roster(root / "roster.json")
            SESSION.load_roster_addresses(root / "roster.json")
            SESSION.load_roster_key(next(root.glob("roster-key-*")))
            gc.collect()
        self.assertEqual([str(w.message)[:80] for w in caught if issubclass(w.category, ResourceWarning)], [])

    def test_every_member_derives_the_same_manifest(self):
        derived = [m.derive_session(0) for m in self.members]
        self.assertEqual(len({canon for canon, _ in derived}), 1)
        self.assertEqual(len({digest for _, digest in derived}), 1)
        session = json.loads(derived[0][0])
        self.assertEqual([v["parties"] for v in session["validators"]], self.members[0].allocation)
        self.assertEqual(session["ports"], [20000, 20999])

    def installed_by(self, member, manifest):
        return member.install_manifest({"epoch": 0, "manifest": manifest})

    def test_an_honest_manifest_installs_everywhere(self):
        manifest = manifest_of(self.members)
        digests = {self.installed_by(m, manifest)["manifest_sha256"] for m in self.members}
        self.assertEqual(len(digests), 1)

    def test_members_build_the_relays_manifest_from_enroll_replies(self):
        """Relay-free handover: each member builds the manifest itself from the enroll replies
        it pulled, in any order; it is the relay's byte for byte (one manifest_sha256)."""
        import session as SESSION
        replies = [{**m.enroll({"epoch": 0}), "extra": 1} for m in self.members]
        manifest = SESSION.manifest(self.members[0].n, list(reversed(replies)))
        self.assertEqual(manifest, SESSION.manifest(self.members[0].n, replies))
        self.assertEqual([e["parties"][0] for e in manifest["members"]], [0, 3, 5, 7])
        self.assertNotIn("extra", manifest["members"][0])
        self.assertEqual(len({self.installed_by(m, manifest)["manifest_sha256"] for m in self.members}), 1)
        with self.assertRaisesRegex(ValueError, "cover"):
            SESSION.manifest(self.members[0].n, replies[1:])

    def tampered(self, mutate):
        manifest = manifest_of(self.members)
        entry = next(e for e in manifest["members"] if e["validator_index"] == 1)
        mutate(manifest, entry)
        return manifest

    def test_relayed_address_is_refused(self):
        bad = self.tampered(lambda m, e: e.update(address="10.9.9.9"))
        with self.assertRaisesRegex(M.Refused, "validator 1: address 10.9.9.9 is not the roster's"):
            self.installed_by(self.members[0], bad)

    def test_relayed_seats_are_refused(self):
        def swap(m, e):
            other = next(x for x in m["members"] if x["validator_index"] == 2)
            e["parties"], other["parties"] = other["parties"], e["parties"]
        with self.assertRaisesRegex(M.Refused, "the floor rule gives"):
            self.installed_by(self.members[0], self.tampered(swap))

    def test_relayed_certificate_is_refused(self):
        # a well-formed certificate for the right party, planted by the scheduler: only the
        # roster statement tells it from the member's own
        p = self.members[1].parties[0]
        pem = pathlib.Path(self.dir.name) / "planted.pem"
        subprocess.run([M.OPENSSL, "req", "-newkey", "ML-DSA-65", "-nodes", "-x509", "-days", "30", "-out",
                        str(pem), "-keyout", str(pem.with_suffix(".key")), "-subj", f"/CN=P{p}",
                        "-addext", "basicConstraints=critical,CA:FALSE", "-addext", f"subjectAltName=DNS:P{p}"],
                       check=True, capture_output=True)

        def plant(m, e):
            e["certs"][str(p)] = pem.read_text()
        with self.assertRaisesRegex(M.Refused, "validator 1: statement does not verify under its roster key"):
            self.installed_by(self.members[0], self.tampered(plant))

    def test_relayed_signature_is_refused(self):
        def flip(m, e):
            sig = bytearray.fromhex(e["statement_sig"]); sig[10] ^= 1; e["statement_sig"] = sig.hex()
        with self.assertRaisesRegex(M.Refused, "validator 1: statement does not verify under its roster key"):
            self.installed_by(self.members[0], self.tampered(flip))

    def test_missing_statement_is_refused(self):
        bad = self.tampered(lambda m, e: e.pop("statement_sig"))
        with self.assertRaisesRegex(M.Refused, "validator 1: no roster statement"):
            self.installed_by(self.members[0], bad)

    def test_statement_from_another_epoch_is_refused(self):
        # validator 1's honest epoch-0 entry, replayed into epoch 1
        stale = next(e for e in manifest_of(self.members, 0)["members"] if e["validator_index"] == 1)
        manifest = manifest_of(self.members, 1)
        manifest["members"] = [stale if e["validator_index"] == 1 else e for e in manifest["members"]]
        with self.assertRaisesRegex(M.Refused, "validator 1: statement does not verify under its roster key"):
            self.members[0].install_manifest({"epoch": 1, "manifest": manifest})

    def test_dytallix_finality_requires_a_pinned_roster(self):
        with self.assertRaisesRegex(ValueError, "roster"):
            make_member(self.dir.name, 0, [1, 1, 1], 3, finality="dytallix", certificate_version=2,
                        rpc="http://127.0.0.1:1", epoch_length=7, state="nr")

    def test_dytallix_finality_allows_attested_precompiled_programs(self):
        # P2-R75 (amends P2-R56): allowed at start; prepare then demands > 1/2 seat attestations
        make_member(self.dir.name, 0, [1, 1, 1], 3, roster=True, finality="dytallix",
                    certificate_version=2, rpc="http://127.0.0.1:1", epoch_length=7,
                    precompiled="pre", state="pc")

    def test_own_roster_entry_must_match(self):
        with self.assertRaisesRegex(ValueError, "roster"):
            make_member(self.dir.name, 0, self.POWERS, 8, roster=True, state="mm",
                        address="10.0.0.99")
        with self.assertRaisesRegex(ValueError, "roster key"):
            make_member(self.dir.name, 0, self.POWERS, 8, roster=True, state="mk",
                        roster_key="roster-key-1")

    def test_roster_may_pin_validators_beyond_the_set(self):
        """Task 7 step 6: the outgoing committee pins a joiner's roster key, to check its
        incoming authorisation (P2-R67); the session covers only the set's validators."""
        m = make_member(self.dir.name, 0, self.POWERS, 8, roster=True, state="sx")
        write_roster(self.dir.name, len(self.POWERS) + 1)  # one validator more than the set
        extra = M.Member(m.config_path)
        self.assertEqual(extra.derive_session(0)[1], m.derive_session(0)[1])
        write_roster(self.dir.name, len(self.POWERS) - 1)  # one of the set missing
        with self.assertRaisesRegex(ValueError, "the roster must list every validator of the set"):
            M.Member(m.config_path)


class MemberSignatureTest(unittest.TestCase):
    """Task 5 step 3: after an accepted phase b, the member assembles sigma from its own parties'
    output and checks it under the epoch key and the message it derived itself."""

    def setUp(self):
        import mldsa65_ref as R
        self.R = R
        self.dir = tempfile.TemporaryDirectory()
        self.key = R.keygen_from_seed(bytes(range(32)))
        self.message = b"tower message"
        mu = R.message_representative(self.key["tr"], self.message)
        rho_pp = R.shake256(self.key["k_seed"] + bytes(32) + mu, 64)
        kappa = 0
        while True:
            self.result = R.attempt(self.key, mu, R.expand_mask(rho_pp, kappa))
            if self.result["accept"]:
                break
            kappa += R.L
        self.mu = mu

    def tearDown(self):
        self.dir.cleanup()

    def member(self, parallel):
        members = [make_member(self.dir.name, i, [1, 1, 1], 3, state=f"st-{parallel}-{i}", parallel=parallel)
                   for i in range(3)]
        manifest = manifest_of(members)
        for m in members:
            m.install_manifest({"epoch": 0, "manifest": manifest})
        m = members[0]
        R, k = self.R, self.key
        state = m.load(0)
        state.update({
            "stage": "keyed", "rho": k["rho"].hex(),
            "t": [(k["t1"][i][j] * (1 << R.D) + k["t0"][i][j]) % R.Q for i in range(R.K) for j in range(R.N)],
            "compiled": {m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")},
            "requests": {"r1": {"type": "checkpoint", "height": 5, "message": self.message.hex(),
                                "mu": self.mu.hex(), "attempts": parallel, "signed": False}}})
        m.save(state)
        return m

    def stdout(self, accept_line, z=None):
        z = z if z is not None else self.result["z"]
        flat_z = [c for poly in z for c in poly]
        flat_h = [int(b) for poly in self.result["h"] for b in poly]
        return (f"{accept_line}\nz [{', '.join(map(str, flat_z))}]\nh [{', '.join(map(str, flat_h))}]\n")

    def run_b(self, m, c_tildes, out):
        state = m.load(0)
        state["pending"] = {"request_id": "r1", "c_tildes": [c.hex() for c in c_tildes]}
        m.save(state)
        launched = ([(out, "")] * len(m.parties), [0] * len(m.parties), 0.1)
        with mock.patch.object(m, "launch", return_value=launched):
            return m.run({"epoch": 0, "phase": "b", "slot": 1, "request_id": "r1"})

    def test_member_assembles_a_signature_that_verifies(self):
        R = self.R
        expected = R.sig_encode(self.result["c_tilde"], self.result["z"], self.result["h"])
        for parallel, line in ((1, "accept 1"), (4, "accept_index 1")):
            m = self.member(parallel)
            c_tildes = [self.result["c_tilde"]] + [bytes(R.CTILDE_BYTES)] * (parallel - 1)
            reply = self.run_b(m, c_tildes, self.stdout(line))
            self.assertTrue(reply["accepted"])
            self.assertEqual(reply["signature"], expected.hex())
            self.assertTrue(R.verify(self.key["public_key"], self.message, bytes.fromhex(reply["signature"])))
            record = m.load(0)["requests"]["r1"]
            self.assertTrue(record["signed"])
            self.assertEqual(record["signature"], expected.hex())

    def test_out_of_range_opened_z_is_refused_and_the_next_attempt_can_start(self):
        R = self.R
        m = self.member(1)
        z = [list(p) for p in self.result["z"]]
        z[0][0] = R.GAMMA1 + 5  # outside the encodable range: sig_encode itself fails
        with self.assertRaisesRegex(M.Refused, "does not verify under the epoch key"):
            self.run_b(m, [self.result["c_tilde"]], self.stdout("accept 1", z))
        state = m.load(0)
        self.assertNotIn("pending", state)
        self.assertFalse(state["requests"]["r1"]["signed"])

    def test_accept_index_selects_the_matching_c_tilde(self):
        R = self.R
        m = self.member(4)
        decoy = bytes([7]) * R.CTILDE_BYTES
        c_tildes = [decoy, decoy, self.result["c_tilde"], decoy]
        reply = self.run_b(m, c_tildes, self.stdout("accept_index 3"))
        self.assertTrue(R.verify(self.key["public_key"], self.message, bytes.fromhex(reply["signature"])))

    def test_tampered_opened_z_is_refused_and_nothing_is_stored(self):
        R = self.R
        m = self.member(1)
        z = [list(p) for p in self.result["z"]]
        z[0][0] = (z[0][0] + 1) % R.Q
        with self.assertRaisesRegex(M.Refused, "does not verify under the epoch key"):
            self.run_b(m, [self.result["c_tilde"]], self.stdout("accept 1", z))
        record = m.load(0)["requests"]["r1"]
        self.assertFalse(record["signed"])
        self.assertNotIn("signature", record)
        self.assertNotIn("pending", m.load(0))  # the aborted attempt leaves nothing to resume


class SubmitTest(unittest.TestCase):
    """Task 5 step 4: every member assembles the certificate itself and submits it through its
    own node. A duplicate (already certified, or already in the mempool) counts as landed."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def tearDown(self):
        DytallixFinalityTest.tearDown(self)

    def setUp(self):
        DytallixFinalityTest.setUp(self)  # same member and stub node, without its tests
        k = R.keygen_from_seed(bytes(range(32)))
        state = self.m.load(0)
        state.update(rho=k["rho"].hex(),
                     t=[(k["t1"][i][j] * (1 << R.D) + k["t0"][i][j]) % R.Q for i in range(R.K) for j in range(R.N)])
        tower = {"epoch": 1, "height": self.HEIGHT, "block_hash": "ab" * 32, "digest": "cd" * 32}
        chain = TOWER_CHAIN.encode()
        message = (b"dytallix/checkpoint-certificate/v1" + len(chain).to_bytes(2, "big") + chain
                   + (1).to_bytes(8, "big") + self.HEIGHT.to_bytes(8, "big")
                   + bytes.fromhex(tower["block_hash"]) + bytes.fromhex(tower["digest"]))
        sigma, _ = R.sign(k, message, bytes(32))
        state["requests"] = {"r1": {"type": "checkpoint", "height": self.HEIGHT, "message": message.hex(),
                                    "mu": "", "attempts": 4, "signed": True, "signature": sigma.hex(),
                                    "tower": tower}}
        self.m.save(state)
        self.key_id = hashlib.sha3_256(k["public_key"]).digest()
        self.sigma = sigma

    def broadcast(self, result=None, error=None):
        body = {"jsonrpc": "2.0", "id": -1}
        body.update({"error": error} if error else {"result": result})
        self.node.raw["broadcast_tx_sync"] = json.dumps(body).encode()

    def sent_certificate(self):
        q = [q for path, q in self.node.seen if path == "/broadcast_tx_sync"]
        self.assertEqual(len(q), 1)
        tx = json.loads(bytes.fromhex(q[0]["tx"][2:]))
        self.assertEqual(tx["type"], "checkpoint_certificate")
        return base64.b64decode(tx["envelope_base64"])

    def test_submit_sends_the_assembled_certificate(self):
        self.broadcast({"code": 0, "log": "", "hash": "AA"})
        reply = self.m.submit({"epoch": 0, "request_id": "r1"})
        self.assertEqual((reply["outcome"], reply["done"], reply["code"]), ("admitted", True, 0))
        cert = self.sent_certificate()
        self.assertEqual(len(cert), 3422)
        self.assertEqual(cert[0], 1)
        self.assertEqual(int.from_bytes(cert[1:9], "big"), 1)
        self.assertEqual(int.from_bytes(cert[9:17], "big"), self.HEIGHT)
        self.assertEqual(cert[17:49].hex(), "ab" * 32)
        self.assertEqual(cert[49:81].hex(), "cd" * 32)
        self.assertEqual(cert[81:113], self.key_id)
        self.assertEqual(cert[113:], self.sigma)
        self.assertEqual(self.m.load(0)["requests"]["r1"]["submitted"]["code"], 0)

    def test_duplicate_rejection_counts_as_landed(self):
        self.tower["last_certified_epoch"] = 3  # a later epoch was certified: this one is stale
        self.broadcast({"code": 1, "log": "TOWER_EPOCH_STALE", "hash": "AA"})
        reply = self.m.submit({"epoch": 0, "request_id": "r1"})
        self.assertEqual((reply["outcome"], reply["done"], reply["last_certified_epoch"]), ("stale", True, 3))
        self.broadcast(error={"code": -32603, "message": "Internal error", "data": "tx already exists in cache"})
        reply = self.m.submit({"epoch": 0, "request_id": "r1"})
        self.assertEqual((reply["outcome"], reply["done"]), ("in_mempool", True))

    def test_other_rejection_is_reported_not_retried_forever(self):
        self.broadcast({"code": 1, "log": "TOWER_SIGNATURE", "hash": "AA"})
        reply = self.m.submit({"epoch": 0, "request_id": "r1"})
        self.assertEqual((reply["outcome"], reply["done"], reply["code"], reply["log"]),
                         ("rejected", False, 1, "TOWER_SIGNATURE"))
        self.assertEqual(len([1 for path, _ in self.node.seen if path == "/broadcast_tx_sync"]), 1)

    def test_submit_before_signing_is_refused(self):
        state = self.m.load(0)
        state["requests"]["r1"]["signed"] = False
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "is not signed"):
            self.m.submit({"epoch": 0, "request_id": "r1"})
        with self.assertRaisesRegex(M.Refused, "was not checked"):
            self.m.submit({"epoch": 0, "request_id": "nope"})

    def test_a_signature_the_cli_refuses_is_not_sent(self):
        state = self.m.load(0)
        sig = bytearray(self.sigma); sig[5] ^= 1
        state["requests"]["r1"]["signature"] = sig.hex()
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "certificate does not verify"):
            self.m.submit({"epoch": 0, "request_id": "r1"})
        self.assertFalse([1 for path, _ in self.node.seen if path == "/broadcast_tx_sync"])


class SubmitRotationTest(unittest.TestCase):
    """Task 6: every member assembles the 5,302 B rotation itself (dytallix-assemble-rotation)
    and submits it through its own node as {"type": "committee_rotation", "envelope_base64"}
    (Plan 1 tower_execution.rs ROTATION_KIND, routed by consensus_settlement.rs wire())."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def setUp(self):
        DytallixRotationTest.setUp(self)
        self.message = bytes.fromhex(DytallixRotationTest.check(self, DytallixRotationTest.request(self))["message"])
        self.sigma, _ = R.sign(self.key, self.message, bytes(32))
        state = self.m.load(0)
        state["requests"]["rot"].update(signed=True, signature=self.sigma.hex())
        state["rotated"] = True
        self.m.save(state)

    def tearDown(self):
        DytallixRotationTest.tearDown(self)

    def keyed(self, *a, **k):
        return DytallixRotationTest.keyed(self, *a, **k)

    def broadcast(self, result=None, error=None):
        SubmitTest.broadcast(self, result, error)

    def sent(self):
        q = [q for path, q in self.node.seen if path == "/broadcast_tx_sync"]
        self.assertEqual(len(q), 1)
        tx = json.loads(bytes.fromhex(q[0]["tx"][2:]))
        self.assertEqual(sorted(tx), ["envelope_base64", "type"])
        self.assertEqual(tx["type"], "committee_rotation")
        return base64.b64decode(tx["envelope_base64"])

    def test_submit_sends_the_assembled_rotation(self):
        self.broadcast({"code": 0, "log": "", "hash": "AA"})
        reply = self.m.submit({"epoch": 0, "request_id": "rot"})
        self.assertEqual((reply["outcome"], reply["done"]), ("admitted", True))
        rot = self.sent()
        self.assertEqual(len(rot), 5302)
        self.assertEqual(rot[0], 1)
        self.assertEqual(int.from_bytes(rot[1:9], "big"), 6)
        self.assertEqual(rot[9:1961], self.incoming_pk)
        self.assertEqual(rot[1961:1993], hashlib.sha3_256(self.key["public_key"]).digest())
        self.assertEqual(rot[1993:], self.sigma)

    def test_a_rotation_already_pending_on_chain_counts_as_landed(self):
        self.keys["pending"] = {"key_id_hex": hashlib.sha3_256(self.incoming_pk).hexdigest(),
                                "effective_epoch": 6}
        for log in ("TOWER_ROTATION_KEY_REUSED", "TOWER_ROTATION_EPOCH"):
            self.broadcast({"code": 1, "log": log, "hash": "AA"})
            reply = self.m.submit({"epoch": 0, "request_id": "rot"})
            self.assertEqual((reply["outcome"], reply["done"]), ("landed", True), log)

    def test_a_refusal_with_another_pending_key_is_rejected(self):
        self.broadcast({"code": 1, "log": "TOWER_ROTATION_EPOCH", "hash": "AA"})
        for pending in (None, {"key_id_hex": "dd" * 32, "effective_epoch": 6},
                        {"key_id_hex": hashlib.sha3_256(self.incoming_pk).hexdigest(), "effective_epoch": 5}):
            self.keys["pending"] = pending
            with self.subTest(pending=pending):
                reply = self.m.submit({"epoch": 0, "request_id": "rot"})
                self.assertEqual((reply["outcome"], reply["done"]), ("rejected", False))
        # a certificate's stale epoch is not a landed rotation
        self.broadcast({"code": 1, "log": "TOWER_EPOCH_STALE", "hash": "AA"})
        self.assertEqual(self.m.submit({"epoch": 0, "request_id": "rot"})["outcome"], "rejected")

    def test_a_malformed_tower_keys_reply_after_the_send_is_rejected_not_a_crash(self):
        self.broadcast({"code": 1, "log": "TOWER_ROTATION_KEY_REUSED", "hash": "AA"})
        for what, keys in (("not base64", None), ("id a number", {"pending": {"key_id_hex": 5, "effective_epoch": 6}}),
                           ("pending a list", {"pending": [1]})):
            if keys is None:
                self.node.raw["abci_query"] = StubNode.ok({"response": {"code": 0, "value": "%%%"}})
            else:
                self.node.raw.pop("abci_query", None)
                self.node.keys = keys
            with self.subTest(what):
                reply = self.m.submit({"epoch": 0, "request_id": "rot"})
                self.assertEqual((reply["outcome"], reply["done"]), ("rejected", False))

    def test_a_rotation_signature_the_cli_refuses_is_not_sent(self):
        state = self.m.load(0)
        sig = bytearray(self.sigma); sig[5] ^= 1
        state["requests"]["rot"]["signature"] = sig.hex()
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "rotation does not verify"):
            self.m.submit({"epoch": 0, "request_id": "rot"})
        self.assertFalse([1 for path, _ in self.node.seen if path == "/broadcast_tx_sync"])


class PartyCertificateTest(unittest.TestCase):
    """Review of step 2 (Critical): a corrupt member signs a valid statement over a certificate
    that names an honest party, or that can issue certificates. MP-SPDZ trusts every certificate
    in Player-Data and checks only the peer name, so each certificate must be a single
    self-signed CA:FALSE certificate whose subject is exactly CN=P<its party>, with no SAN."""

    POWERS = [3, 2, 2, 1]

    def setUp(self):
        import session as S
        self.S = S
        self.dir = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.dir.name)
        self.members = [make_member(self.dir.name, i, self.POWERS, 8, roster=True, state=f"state-{i}")
                        for i in range(len(self.POWERS))]

    def tearDown(self):
        self.dir.cleanup()

    def mint(self, name, *args):
        pem, key = self.root / f"{name}.pem", self.root / f"{name}.key"
        subprocess.run([M.OPENSSL, "req", "-newkey", "ML-DSA-65", "-nodes", "-x509", "-days", "30",
                        "-out", str(pem), "-keyout", str(key), *args], check=True, capture_output=True)
        return pem.read_text()

    def issued_by(self, issuer, subject):
        csr, key, pem = (self.root / f"{subject}.{x}" for x in ("csr", "lkey", "lpem"))
        subprocess.run([M.OPENSSL, "req", "-newkey", "ML-DSA-65", "-nodes", "-out", str(csr), "-keyout",
                        str(key), "-subj", f"/CN={subject}"], check=True, capture_output=True)
        subprocess.run([M.OPENSSL, "x509", "-req", "-in", str(csr), "-CA", str(self.root / f"{issuer}.pem"),
                        "-CAkey", str(self.root / f"{issuer}.key"), "-CAcreateserial", "-out", str(pem), "-days", "30"],
                       check=True, capture_output=True)
        return pem.read_text()

    def corrupt_member_plants(self, pem):
        """Validator 1 replaces its first party's certificate and signs a valid statement."""
        manifest = manifest_of(self.members)
        e = next(x for x in manifest["members"] if x["validator_index"] == 1)
        e["certs"][str(e["parties"][0])] = pem
        fps = {str(p): M.fingerprint(e["certs"][str(p)]) for p in e["parties"]}
        key = self.S.load_roster_key(self.root / "roster-key-1")
        e["statement_sig"] = self.S.sign_statement(key, self.S.statement(
            "test-chain", 0, 1, e["parties"], e["address"], fps))
        return manifest

    def refused(self, pem, reason):
        with self.assertRaisesRegex(M.Refused, f"validator 1: certificate P\\d+ {reason}"):
            self.members[0].install_manifest({"epoch": 0, "manifest": self.corrupt_member_plants(pem)})

    def test_enroll_mints_ca_false_certificates(self):
        e = self.members[0].enroll({"epoch": 0})
        text = subprocess.run([M.OPENSSL, "x509", "-noout", "-text"], input=next(iter(e["certs"].values())),
                              capture_output=True, text=True, check=True).stdout
        lines = [line.strip() for line in text.splitlines()]
        self.assertIn("CA:FALSE", lines)
        self.assertIn("Public Key Algorithm: ML-DSA-65", lines)
        self.assertIsNone(M.party_certificate_problem(next(iter(e["certs"].values())),
                                                      next(iter(e["certs"]))))

    def test_certificate_naming_another_party_is_refused(self):
        self.refused(self.mint("other", "-subj", "/CN=P0", "-addext", "basicConstraints=critical,CA:FALSE"),
                     "is not exactly CN=P")

    def test_certificate_that_can_issue_is_refused(self):
        p = self.members[1].parties[0]  # the planted party's own name, but a CA certificate
        self.refused(self.mint("ca", "-subj", f"/CN=P{p}", "-addext", "basicConstraints=critical,CA:TRUE"),
                     "is not CA:FALSE")

    def test_certificate_without_ca_false_is_refused(self):
        p = self.members[1].parties[0]  # openssl's default self-signed certificate
        self.refused(self.mint("noext", "-subj", f"/CN=P{p}"), "is not CA:FALSE")

    def test_certificate_with_another_alternative_name_is_refused(self):
        p = self.members[1].parties[0]
        self.refused(self.mint("san", "-subj", f"/CN=P{p}", "-addext", "basicConstraints=critical,CA:FALSE",
                               "-addext", "subjectAltName=DNS:P0"), "does not have exactly the alternative name")

    def test_certificate_with_two_alternative_names_is_refused(self):
        p = self.members[1].parties[0]
        self.refused(self.mint("san2", "-subj", f"/CN=P{p}", "-addext", "basicConstraints=critical,CA:FALSE",
                               "-addext", f"subjectAltName=DNS:P{p},DNS:P0"),
                     "does not have exactly the alternative name")

    def test_certificate_without_alternative_name_is_refused(self):
        p = self.members[1].parties[0]  # OpenSSL 4 checks peer names only against subjectAltName
        self.refused(self.mint("nosan", "-subj", f"/CN=P{p}", "-addext", "basicConstraints=critical,CA:FALSE"),
                     "does not have exactly the alternative name")

    def test_rsa_certificate_is_refused(self):
        p = self.members[1].parties[0]  # MP-SPDZ's TLS accepts only ML-DSA-65 (ssl_sockets.h)
        pem, key = self.root / "rsa.pem", self.root / "rsa.key"
        subprocess.run([M.OPENSSL, "req", "-newkey", "rsa:3072", "-nodes", "-x509", "-days", "30",
                        "-out", str(pem), "-keyout", str(key), "-subj", f"/CN=P{p}",
                        "-addext", "basicConstraints=critical,CA:FALSE",
                        "-addext", f"subjectAltName=DNS:P{p}"], check=True, capture_output=True)
        self.refused(pem.read_text(), "is not an ML-DSA-65 key")

    def test_certificate_issued_by_another_is_refused(self):
        p = self.members[1].parties[0]
        self.mint("anchor", "-subj", "/CN=P9", "-addext", "basicConstraints=critical,CA:FALSE")
        self.refused(self.issued_by("anchor", f"P{p}"), "is not self-signed")

    def test_two_certificates_in_one_entry_are_refused(self):
        p = self.members[1].parties[0]
        one = self.mint("one", "-subj", f"/CN=P{p}", "-addext", "basicConstraints=critical,CA:FALSE")
        self.refused(one + one, "is not a single certificate")


class SchedulerDytallixTest(unittest.TestCase):
    """Task 5 step 5: under dytallix finality the scheduler only triggers. It builds no message,
    never certifies, and asks every member to submit; members must all hold its sigma."""

    def setUp(self):
        import run_committee_signing as RCS
        self.RCS = RCS
        self.dir = tempfile.TemporaryDirectory()
        self.d = pathlib.Path(self.dir.name) / "svc"
        (self.d / "inbox").mkdir(parents=True)
        (self.d / "inbox" / "000-checkpoint.json").write_text(json.dumps(
            {"type": "checkpoint", "epoch": 1, "height": 7, "block_hash": "ab" * 32, "digest": "cd" * 32}))
        (self.d / "stop").write_text("")
        self.sigma = bytes(range(256)) * 12 + bytes(237)  # 3,309 bytes: only compared, never verified here
        test = self

        class Committee:
            parties, members_check, measurements = 3, True, []

            def __init__(self):
                self.calls, self.last_replies, self.scrubbed = [], [], []

            def check_request(self, name, req, message):
                self.calls.append(("check", name, message))
                return [b"member message"] * 3

            def submit(self, name):
                self.calls.append(("submit", name))
                return test.outcomes

            def scrub(self):
                self.scrubbed.append("stop")

            def scrub_if_new_key_in_force(self):
                self.scrubbed.append("in force?")
                return False

            def rotation_signed(self):
                return test.members_rotation_signed

            def certified(self, tower_epoch, wait_s=0):
                self.calls.append(("certified", tower_epoch))
                return test.members_certified

            def quorum_check(self, key_id_hex):
                self.calls.append(("quorum", key_id_hex))
                return test.quorum.pop(0) if len(test.quorum) > 1 else test.quorum[0]

        self.committee = Committee()
        self.quorum = [{"ok": True, "members": 3}]
        self.quorum_poll_s = 0
        self.members_rotation_signed, self.members_certified = False, True
        self.outcomes = [{"outcome": "admitted", "done": True, "code": 0},
                         {"outcome": "in_mempool", "done": True}, {"outcome": "stale", "done": True}]
        self.member_sigmas = [self.sigma.hex()] * 3

    def tearDown(self):
        self.dir.cleanup()

    def serve(self, request_retries=0, name="000-checkpoint"):
        args = types.SimpleNamespace(
            service_dir=str(self.d), epoch=1, chain_id="dyt", finality="dytallix", parties=3,
            protocol="malicious-atlas-party.x", request_retries=request_retries, parallel=1, service_idle_timeout=5,
            in_force_poll_s=0, quorum_poll_s=self.quorum_poll_s,
            certificate_version=1, validator_set=None, validator_set_hash=None,
            report=str(self.d / "summary.json"))
        key = {"public_key": bytes(1952), "tr": bytes(64)}

        def signed(committee, *a, **k):
            committee.last_replies = [{"signature": s} for s in self.member_sigmas]
            return self.sigma, [{"attempt": 0}]

        def never(*a, **k):
            raise AssertionError("the scheduler certified under dytallix finality")

        with mock.patch.object(self.RCS, "sign_message", signed), mock.patch.object(self.RCS, "certify", never), \
                mock.patch.object(self.RCS, "signing_message", never), mock.patch.object(self.RCS.time, "sleep"), \
                contextlib.redirect_stdout(io.StringIO()):
            try:
                self.RCS.epoch_service(self.committee, args, key, bytes(32), None, {"key_setup": "dealerless"})
            except SystemExit:
                pass
        return json.loads((self.d / "out" / f"{name}.json").read_text()) if name else None

    # --- Task 8a step 2: the quorum check before the first signing

    def test_quorum_is_checked_once_before_the_first_signing(self):
        inbox = self.d / "inbox"
        (inbox / "001-checkpoint.json").write_text(json.dumps(
            {"type": "checkpoint", "epoch": 1, "height": 8, "block_hash": "ab" * 32, "digest": "cd" * 32}))
        self.serve()
        key_id = hashlib.sha3_256(bytes(1952)).hexdigest()
        quorum = [c for c in self.committee.calls if c[0] == "quorum"]
        self.assertEqual(quorum, [("quorum", key_id)])
        self.assertEqual(self.committee.calls.index(quorum[0]), 0)  # before any check or signing
        self.assertTrue((self.d / "out" / "001-checkpoint.json").exists())
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertTrue(summary["quorum"]["ok"])

    def test_missing_seat_means_no_attempt_and_nothing_written(self):
        """Missing seat or another key id: no member check, no MPC, no out/ or done/ file, the
        request stays in the inbox and the shares stay (a lagging pause, not a scrub)."""
        (self.d / "stop").unlink()
        self.quorum = [{"ok": False, "error": "member2: unreachable"}]
        clock = iter(range(0, 10**6, 10))
        with mock.patch.object(self.RCS.time, "time", lambda: next(clock)):
            self.serve(name=None)
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual((summary["ended_by"], summary["ok"], summary["scrubbed"]), ("no quorum", False, False))
        self.assertEqual(summary["quorum"], {"ok": False, "error": "member2: unreachable"})
        self.assertFalse(self.committee.scrubbed)
        self.assertEqual({c[0] for c in self.committee.calls}, {"quorum"})
        self.assertEqual(list((self.d / "out").iterdir()), [])
        self.assertEqual(list((self.d / "done").iterdir()), [])
        self.assertTrue((self.d / "inbox" / "000-checkpoint.json").exists())

    def test_quorum_is_asked_again_until_every_seat_answers(self):
        self.quorum = [{"ok": False, "error": "member1: Refused"}, {"ok": False, "error": "x"},
                       {"ok": True, "members": 3}]
        (self.d / "stop").unlink()  # a stop is deliberate: it would scrub and end the wait
        clock = iter([0] * 30 + list(range(100, 10**6, 10)))  # idle only after the signing
        with mock.patch.object(self.RCS.time, "time", lambda: next(clock)):
            self.serve()
        self.assertEqual(sum(c[0] == "quorum" for c in self.committee.calls), 3)
        self.assertTrue((self.d / "out" / "000-checkpoint.json").exists())

    def test_quorum_is_asked_at_most_once_per_poll_interval(self):
        """No ssh storm: a failed quorum is asked again only after quorum_poll_s (default 60 s)."""
        (self.d / "stop").unlink()
        self.quorum = [{"ok": False, "error": "member2: unreachable"}]
        self.quorum_poll_s = 60
        clock = iter(range(0, 10**6, 1))  # one second per reading; the idle timeout is 5 s
        with mock.patch.object(self.RCS.time, "time", lambda: next(clock)):
            self.serve(name=None)
        self.assertEqual(self.committee.calls, [("quorum", hashlib.sha3_256(bytes(1952)).hexdigest())])
        self.assertEqual(json.loads((self.d / "summary.json").read_text())["ended_by"], "no quorum")
        self.assertEqual((list((self.d / "out").iterdir()), list((self.d / "done").iterdir())), ([], []))

    # --- Task 8 step 0: scrub only on a deliberate end

    def test_service_exception_keeps_shares(self):
        def boom(name, req, message):
            raise OSError("disk full")  # not a request refusal: the service itself fails
        self.committee.check_request = boom
        with self.assertRaises(OSError):
            self.serve()
        self.assertFalse(self.committee.scrubbed)

    def test_idle_timeout_keeps_shares(self):
        (self.d / "inbox" / "000-checkpoint.json").unlink()
        (self.d / "stop").unlink()
        clock = iter(range(0, 10**6, 10))
        with mock.patch.object(self.RCS.time, "time", lambda: next(clock)):
            self.serve(name=None)
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual((summary["ended_by"], summary["scrubbed"]), ("idle timeout", False))
        self.assertFalse(self.committee.scrubbed)

    def test_idle_timeout_waits_for_a_signed_rotations_scrub(self):
        """Review fix 1: a signed rotation keeps the service polling past the idle timeout until
        the members scrub; its shares are never left behind by an idle exit."""
        (self.d / "inbox" / "000-checkpoint.json").unlink()
        (self.d / "stop").unlink()
        self.members_rotation_signed = True  # signed before this run: also review fix 2
        asks = []
        def in_force():
            asks.append(1)
            return len(asks) >= 50  # long after the 5 s idle timeout (the clock steps 10 s)
        self.committee.scrub_if_new_key_in_force = in_force
        clock = iter(range(0, 10**7, 10))
        with mock.patch.object(self.RCS.time, "time", lambda: next(clock)):
            self.serve(name=None)
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual((summary["ended_by"], summary["scrubbed"]), ("new key in force", True))
        self.assertEqual(len(asks), 50)

    def test_a_restarted_service_learns_the_signed_rotation_from_the_members(self):
        """Review fix 2: rotation_signed is seeded from the members, not only this run."""
        (self.d / "inbox" / "000-checkpoint.json").unlink()
        (self.d / "stop").unlink()
        self.members_rotation_signed = True
        self.committee.scrub_if_new_key_in_force = lambda: True
        self.serve(name=None)
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual((summary["ended_by"], summary["scrubbed"]), ("new key in force", True))

    def test_certified_is_its_own_field_not_folded_into_ok(self):
        """Review fix 3: done (admitted, in mempool, stale) is not on chain. certified = every
        member's node shows last_certified_epoch >= the request's tower epoch."""
        entry = self.serve()
        self.assertIn(("certified", 1), self.committee.calls)
        self.assertTrue(entry["certified"])
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertTrue(summary["certified"] and summary["ok"])
        self.setUp()
        self.members_certified = False
        entry = self.serve()
        self.assertFalse(entry["certified"])
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual((summary["certified"], summary["ok"]), (False, True))

    def test_scrub_only_after_new_key_in_force_or_explicit_stop(self):
        # an explicit stop scrubs
        self.serve()
        self.assertEqual(self.committee.scrubbed, ["stop"])
        self.assertTrue(json.loads((self.d / "summary.json").read_text())["scrubbed"])
        # a signed rotation alone does not; the members scrub once their nodes show the new key
        # in force (here on the third ask), and the epoch then ends
        self.setUp()
        (self.d / "stop").unlink()
        inbox = self.d / "inbox"
        os.replace(inbox / "000-checkpoint.json", inbox / "000-rotation.json")
        (inbox / "000-rotation.json").write_text(json.dumps(
            {"type": "rotation", "effective_epoch": 6, "new_public_key": "ab" * 1952, "incoming_epoch": 1}))
        answers = [False, False, True]
        self.committee.scrub_if_new_key_in_force = lambda: (self.committee.scrubbed.append("in force?"),
                                                            answers.pop(0))[1]
        self.serve(name="000-rotation")
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual((summary["ended_by"], summary["scrubbed"]), ("new key in force", True))
        self.assertEqual(self.committee.scrubbed, ["in force?"] * 3)

    def test_a_rotation_is_triggered_submitted_and_the_epoch_goes_on(self):
        """Task 6: the scheduler relays the rotation request untouched (members check it on
        their own nodes and own incoming state) and has every member submit it. P2-R48: the
        epoch does not end; the old key keeps certifying epochs before effective_epoch."""
        inbox = self.d / "inbox"
        os.replace(inbox / "000-checkpoint.json", inbox / "001-checkpoint.json")
        rotation = {"type": "rotation", "effective_epoch": 6, "new_public_key": "ab" * 1952, "incoming_epoch": 1}
        (inbox / "000-rotation.json").write_text(json.dumps(rotation))
        entry = self.serve(name="000-rotation")
        self.assertEqual([c for c in self.committee.calls if c[0] != "quorum"], [("check", "000-rotation", None), ("submit", "000-rotation"),
                                                ("check", "001-checkpoint", None), ("submit", "001-checkpoint"),
                                                ("certified", 1)])
        self.assertTrue(entry["accepted"] and entry["members_signatures_agree"])
        self.assertEqual(entry["type"], "rotation")
        summary = json.loads((self.d / "summary.json").read_text())
        self.assertEqual(summary["ended_by"], "stop")
        self.assertTrue((self.d / "out" / "001-checkpoint.json").exists())

    def test_scheduler_submits_through_members_and_never_certifies(self):
        entry = self.serve()
        self.assertEqual([c for c in self.committee.calls if c[0] != "quorum"], [("check", "000-checkpoint", None), ("submit", "000-checkpoint"),
                                                ("certified", 1)])
        self.assertTrue(entry["accepted"])
        self.assertTrue(entry["members_signatures_agree"])
        self.assertEqual([o["outcome"] for o in entry["submitted"]], ["admitted", "in_mempool", "stale"])
        self.assertFalse((self.d / "out" / "000-checkpoint.cert").exists())

    def test_a_member_holding_another_sigma_fails_the_check(self):
        self.member_sigmas[2] = "00" * 3309
        self.assertFalse(self.serve()["members_signatures_agree"])
        self.assertFalse(json.loads((self.d / "summary.json").read_text())["ok"])

    def test_no_member_done_fails_the_epoch(self):
        self.outcomes = [{"outcome": "rejected", "done": False, "code": 1, "log": "TOWER_SIGNATURE"}] * 3
        entry = self.serve()
        self.assertEqual([o["log"] for o in entry["submitted"]], ["TOWER_SIGNATURE"] * 3)
        self.assertFalse(json.loads((self.d / "summary.json").read_text())["ok"])

    def test_one_member_error_keeps_the_others_outcomes(self):
        self.outcomes = [{"outcome": "admitted", "done": True, "code": 0},
                         {"outcome": "error", "done": False, "error": "node down"},
                         {"outcome": "in_mempool", "done": True}]
        entry = self.serve()
        self.assertEqual([o["outcome"] for o in entry["submitted"]], ["admitted", "error", "in_mempool"])
        self.assertTrue(json.loads((self.d / "summary.json").read_text())["ok"])

    def test_submit_is_asked_again_when_no_member_is_done(self):
        undone = [{"outcome": "error", "done": False, "error": "node down"}] * 3
        answers = [undone, self.outcomes]
        self.committee.submit = lambda name: answers.pop(0)
        args_retries = 1
        entry = self.serve(request_retries=args_retries)
        self.assertEqual(entry["submit_tries"], 2)
        self.assertNotIn("submit_pending", entry)

    def test_a_certificate_never_sent_is_marked_pending(self):
        self.outcomes = [{"outcome": "error", "done": False, "error": "node down"}] * 3
        entry = self.serve()
        self.assertTrue(entry["submit_pending"])

    def test_scheduler_needs_members_for_dytallix(self):
        p = subprocess.run([sys.executable, str(SCRIPTS / "run_committee_signing.py"), "--mpspdz", "x",
                            "--parties", "3", "--finality", "dytallix", "--service-dir", self.dir.name, "--chain-id", "c",
                            "--epoch", "1"], capture_output=True, text=True)
        self.assertEqual(p.returncode, 2)
        self.assertIn("--finality dytallix needs --members", p.stderr)


MPSPDZ_DIR = os.environ.get("LATAGG_MPSPDZ")


class SeatVectorTest(unittest.TestCase):
    """Plan 2 Task 7 step 1: the seat vector at a tower boundary h comes from the validator set
    and powers this member's own node serves at h (validators?height=h), apportioned with the
    floor rule at the configured S. The member finds itself by validator address, since the
    set (and so any index) changes between epochs."""

    GATE = [12, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]  # P2-R42: seats = powers at S = 63

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.node = StubNode(DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, {}, {})
        self.addCleanup(self.node.close)
        self.addCleanup(self.dir.cleanup)
        self.serve(self.GATE)

    @staticmethod
    def address(i):
        return "%040X" % (0xA0 + i)

    def serve(self, powers):
        validators = [{"address": self.address(i), "pub_key": {"type": "cometbft/PubKeyMlDsa65", "value": ""},
                       "voting_power": str(p), "proposer_priority": "0"} for i, p in enumerate(powers)]
        self.node.validators = {"jsonrpc": "2.0", "id": -1, "result": {
            "block_height": str(DytallixFinalityTest.HEIGHT), "validators": validators,
            "count": str(len(validators)), "total": str(len(validators))}}

    def member(self, address_index=0, seats=63, **extra):
        return make_member(self.dir.name, 0, [1, 1, 1], seats, rpc=self.node.url,
                           validator_address=self.address(address_index).lower(), **extra)

    def test_seat_vector_from_validators_at_h(self):
        vector = self.member().seat_vector_at(DytallixFinalityTest.HEIGHT)
        self.assertEqual(vector["n"], 63)
        self.assertEqual(vector["seats"], [[self.address(i), p] for i, p in enumerate(self.GATE)])
        self.assertEqual(vector["parties"], list(range(12)))
        self.assertEqual(vector["height"], DytallixFinalityTest.HEIGHT)
        self.serve([2 * p for p in self.GATE])  # seats are apportioned, not the powers themselves
        self.assertEqual(self.member().seat_vector_at(DytallixFinalityTest.HEIGHT)["seats"],
                         [[self.address(i), p] for i, p in enumerate(self.GATE)])

    def test_member_found_by_address_not_index(self):
        vector = self.member(address_index=2).seat_vector_at(DytallixFinalityTest.HEIGHT)  # validator_index 0
        self.assertEqual(vector["parties"], list(range(20, 26)))  # after 12 + 8 seats

    def test_member_without_seats_at_h_is_refused(self):
        self.serve(self.GATE[:-1] + [0])
        with self.assertRaisesRegex(M.Refused, "holds no seat"):
            self.member(address_index=15).seat_vector_at(DytallixFinalityTest.HEIGHT)
        with self.assertRaisesRegex(M.Refused, "is not in the validator set"):
            self.member(address_index=16).seat_vector_at(DytallixFinalityTest.HEIGHT)
        m = make_member(self.dir.name, 0, [1, 1, 1], 63, rpc=self.node.url)
        with self.assertRaisesRegex(M.Refused, "validator_address"):
            m.seat_vector_at(DytallixFinalityTest.HEIGHT)

    def test_s_not_above_3n_at_h_refuses_the_epoch(self):
        self.serve(self.GATE + [1] * 5)  # N = 21, 3N = 63, S = 63
        with self.assertRaisesRegex(M.Refused, "S > 3N"):
            self.member(require_floor_guarantee=True).seat_vector_at(DytallixFinalityTest.HEIGHT)

    def test_n_below_3_at_h_refuses_the_epoch(self):
        self.serve([1, 1])
        with self.assertRaisesRegex(M.Refused, "at least 3"):
            self.member(seats=3).seat_vector_at(DytallixFinalityTest.HEIGHT)  # floor gives 1 + 1

    def test_malformed_validators_are_refused(self):
        for bad in ({"voting_power": "-1"}, {"voting_power": "x"}, {"address": 7}, {"voting_power": None}):
            self.serve(self.GATE)
            self.node.validators["result"]["validators"][3].update(bad)
            with self.assertRaisesRegex(M.Refused, "validators at"):
                self.member().seat_vector_at(DytallixFinalityTest.HEIGHT)


@unittest.skipUnless(CLI.exists(), f"{CLI} not built (cargo build --all-features --bins)")
class IncomingQuorumTest(unittest.TestCase):
    """Plan 2 Task 7 step 3 (D6-1 option 2, B-6, P2-R67): with rotation_key_source
    "incoming-quorum" the outgoing member signs committee-rotation/v1 only if the new key comes
    with roster-key signatures, over dytallix-incoming-key/v1 (chain id, effective epoch,
    SHA3-256 of the key), from incoming validators holding more than 2/3 of the incoming seats
    at seats_height (from its own node). Fixtures: four validators, one seat each at S = 4."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False,
                      "epoch_length": self.EPOCH_LENGTH, "key_id_hex": "",
                      "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        self.keys = {"current_key_id_hex": "", "current_effective_epoch": 0, "floor_epoch": 0,
                     "pending": None, "max_key_age_epochs": 4}
        self.node = StubNode(self.NAME, self.HEIGHT, self.tower, self.keys)
        self.addCleanup(self.node.close)
        self.addresses = [fixture_address(self.NAME, i) for i in range(4)]
        m = make_member(self.dir.name, 0, [1, 1, 1, 1], 4, roster=True, finality="dytallix",
                        certificate_version=2, chain_id=TOWER_CHAIN, rpc=self.node.url,
                        latagg_checkpoint=str(CLI), epoch_length=self.EPOCH_LENGTH,
                        rotation_key_source="incoming-quorum", validator_address=self.addresses[0])
        roster = json.loads((pathlib.Path(self.dir.name) / "roster.json").read_text())
        for e in roster["validators"]:
            e["validator_address"] = self.addresses[e["validator_index"]]
        (pathlib.Path(self.dir.name) / "roster.json").write_text(json.dumps(roster))
        self.m = M.Member(m.config_path)
        k = R.keygen_from_seed(bytes(range(32)))
        self.m.epoch_dir(0).mkdir(parents=True, exist_ok=True)
        state = self.m.load(0)
        state.update(stage="keyed", rho=k["rho"].hex(), seat_vector=fixture_seat_vector(self.NAME, self.HEIGHT),
                     t=[(k["t1"][i][j] * (1 << R.D) + k["t0"][i][j]) % R.Q for i in range(R.K) for j in range(R.N)])
        self.m.save(state)
        self.tower["key_id_hex"] = self.keys["current_key_id_hex"] = hashlib.sha3_256(k["public_key"]).hexdigest()
        self.new_key = R.keygen_from_seed(bytes([9]) * 32)["public_key"]

    def authorise(self, signers, effective_epoch=1, chain_id=TOWER_CHAIN, new_key=None):
        import session as SESSION
        message = SESSION.incoming_authorisation(chain_id, effective_epoch, new_key or self.new_key)
        return [{"validator_address": self.addresses[i].lower(),
                 "signature": SESSION.sign_statement(R.keygen_from_seed(roster_seed(i)), message)}
                for i in signers]

    def request(self, signers=(0, 1, 2), **change):
        return {"type": "rotation", "effective_epoch": 1, "new_public_key": self.new_key.hex(),
                "seats_height": self.HEIGHT, "incoming_authorisations": self.authorise(signers), **change}

    def refused(self, request, pattern):
        before = tree_digest(self.m.state_root)
        with self.assertRaisesRegex(M.Refused, pattern):
            self.m.check({"epoch": 0, "request_id": "rot", "request": request})
        self.assertEqual(tree_digest(self.m.state_root), before, "a refused request stored something")

    def test_rotation_signed_with_incoming_quorum(self):
        reply = self.m.check({"epoch": 0, "request_id": "rot", "request": self.request()})
        self.assertEqual(reply["message"], rotation_cli_message(TOWER_CHAIN, 1, self.new_key.hex()))
        self.assertEqual(self.m.load(0)["rotation"], {"effective_epoch": 1, "new_public_key": self.new_key.hex()})

    def test_the_outgoing_member_need_not_sign_or_be_incoming(self):
        self.m.check({"epoch": 0, "request_id": "rot", "request": self.request(signers=(1, 2, 3))})

    def test_rotation_refused_below_quorum(self):
        self.refused(self.request(signers=(0, 1)), "2 of 4 seats; a quorum needs more than 2/3")

    def test_rotation_refused_when_a_signer_is_not_in_the_incoming_map(self):
        request = self.request()
        request["incoming_authorisations"].append({"validator_address": "%040X" % 1, "signature": "00"})
        self.refused(request, f"holds no seat in the incoming map at {self.HEIGHT}")

    def test_refuses_bad_duplicate_or_misdirected_authorisations(self):
        twice = self.request()
        twice["incoming_authorisations"].append(twice["incoming_authorisations"][0])
        bad = self.request()
        bad["incoming_authorisations"][1]["signature"] = "00" * 3309
        cases = [
            ("duplicate", twice, "signs twice"),
            ("bad signature", bad, "does not verify"),
            ("another epoch", self.request(incoming_authorisations=self.authorise((0, 1, 2), effective_epoch=2)),
             "does not verify"),
            ("another chain", self.request(incoming_authorisations=self.authorise((0, 1, 2), chain_id="other")),
             "does not verify"),
            ("another key", self.request(incoming_authorisations=self.authorise(
                (0, 1, 2), new_key=R.keygen_from_seed(bytes([8]) * 32)["public_key"])), "does not verify"),
            ("none", self.request(incoming_authorisations=[]), "incoming_authorisations"),
            ("not a list", self.request(incoming_authorisations={"x": 1}), "incoming_authorisations"),
            ("malformed entry", self.request(incoming_authorisations=[{"validator_address": 5}]), "malformed"),
            ("no seats_height", {k: v for k, v in self.request().items() if k != "seats_height"}, "seats_height"),
            ("not a boundary", self.request(seats_height=self.HEIGHT + 1), "not a tower epoch boundary"),
            # review finding 1: the quorum is the incoming seats at effective_epoch * E, nowhere else
            ("another boundary", self.request(seats_height=self.HEIGHT * 2), f"seats_height {self.HEIGHT * 2} is not effective_epoch 1"),
        ]
        for what, request, pattern in cases:
            with self.subTest(what):
                self.refused(request, pattern)

    def serve_powers(self, powers):
        body = json.loads(json.dumps(self.node.validators))
        body["result"]["validators"] = body["result"]["validators"][:len(powers)]
        for v, p in zip(body["result"]["validators"], powers):
            v["voting_power"] = str(p)
        body["result"]["count"] = body["result"]["total"] = str(len(powers))
        self.node.validators = body

    def test_quorum_is_strictly_more_than_two_thirds_of_seats(self):
        self.serve_powers([1, 1, 1])  # S = 4: one seat each, n = 3; two signers hold exactly 2/3
        self.refused(self.request(signers=(1, 2)), "2 of 3 seats; a quorum needs more than 2/3")

    def test_quorum_counts_seats_not_signers(self):
        self.serve_powers([2, 1, 1])  # S = 4: seats 2, 1, 1
        self.m.check({"epoch": 0, "request_id": "rot", "request": self.request(signers=(0, 1))})  # 3 of 4

    def test_roster_addresses_compare_case_insensitively(self):
        roster = json.loads((pathlib.Path(self.dir.name) / "roster.json").read_text())
        for e in roster["validators"]:
            e["validator_address"] = e["validator_address"].lower()
        (pathlib.Path(self.dir.name) / "roster.json").write_text(json.dumps(roster))
        self.m = M.Member(self.m.config_path)
        self.m.check({"epoch": 0, "request_id": "rot", "request": self.request()})

    def test_one_roster_key_pinned_under_two_addresses_is_refused(self):
        """Review finding 7: it would count one key's signature for two validators' seats."""
        roster = json.loads((pathlib.Path(self.dir.name) / "roster.json").read_text())
        roster["validators"][1]["roster_public_key"] = roster["validators"][0]["roster_public_key"]
        (pathlib.Path(self.dir.name) / "roster.json").write_text(json.dumps(roster))
        with self.assertRaisesRegex(ValueError, "pinned under two validator addresses"):
            M.Member(self.m.config_path)

    def test_a_signer_without_a_roster_key_is_refused(self):
        roster = json.loads((pathlib.Path(self.dir.name) / "roster.json").read_text())
        del roster["validators"][2]["validator_address"]
        (pathlib.Path(self.dir.name) / "roster.json").write_text(json.dumps(roster))
        self.m = M.Member(self.m.config_path)
        self.refused(self.request(), "no roster key")


class MemberAuthoriseTest(IncomingQuorumTest):
    """Relay-free handover (P2-R67 without the relay): an incoming member signs the incoming
    authorisation itself, with its own roster key, only for its own finished keygen's key,
    keyed for the seats at effective_epoch * E; the outgoing members verify it as before."""

    def setUp(self):
        super().setUp()
        state = self.m.load(0)  # keyed through the ledger for index 1 (Rule rot)
        state["key_index"] = 1
        state.setdefault("key_setup", {"runs_used": 1, "outcome": "adopted", "discarded": []})["run_id"] = "ab" * 32
        self.m.save(state)

    def test_authorise_refuses_a_key_set_up_for_another_index(self):
        state = self.m.load(0)
        state["key_index"] = 2
        self.m.save(state)
        before = tree_digest(self.m.state_root)
        with self.assertRaisesRegex(M.Refused, "set up for index 2, not effective epoch 1"):
            self.authorise()
        self.assertEqual(tree_digest(self.m.state_root), before)

    def test_authorise_refuses_a_key_with_no_run_id(self):
        state = self.m.load(0)
        del state["key_setup"]["run_id"]
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "no recorded run id"):
            self.authorise()

    def own_key(self):
        return self.m.key(self.m.load(0))["public_key"]

    def authorise(self, signers=None, **change):
        if signers is not None:  # the parent's fixture helper
            return super().authorise(signers, **change)
        return self.m.authorise({"epoch": 0, "effective_epoch": 1, "new_public_key": self.own_key().hex(),
                                 **change})

    def test_an_incoming_member_authorises_its_own_key(self):
        import session as SESSION
        reply = self.authorise()
        self.assertEqual(reply["validator_address"], self.addresses[0])
        message = SESSION.incoming_authorisation(TOWER_CHAIN, 1, self.own_key())
        self.assertTrue(SESSION.verify_statement(self.m.roster_key["public_key"], message, reply["signature"]))
        self.assertEqual(reply["new_public_key"], self.own_key().hex())

    def test_authorise_refusals(self):
        for change, pattern in (({"new_public_key": self.new_key.hex()}, "not this member's own key"),
                                ({"effective_epoch": 2}, "keyed for the seats at"),
                                ({"new_public_key": "zz"}, "new_public_key")):
            with self.subTest(change=change):
                before = tree_digest(self.m.state_root)
                with self.assertRaisesRegex(M.Refused, pattern):
                    self.authorise(**change)
                self.assertEqual(tree_digest(self.m.state_root), before)

    def test_authorise_needs_a_finished_keygen(self):
        state = self.m.load(0)
        key = self.own_key()
        state["stage"] = "coined"
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "finished keygen"):
            self.m.authorise({"epoch": 0, "effective_epoch": 1, "new_public_key": key.hex()})

    def test_authorise_needs_a_seat_in_the_stored_vector(self):
        state = self.m.load(0)
        state["seat_vector"]["seats"] = [[a, 0 if a == self.addresses[0] else 1]
                                         for a, _ in state["seat_vector"]["seats"]]
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "holds no seat"):
            self.authorise()

    def test_authorise_is_a_member_command(self):
        self.assertIn("authorise", M.COMMANDS)

    def test_the_outgoing_member_accepts_member_made_authorisations(self):
        """End to end at unit level: three members' own authorisations make the quorum."""
        auths = [self.authorise()]
        for i in (1, 2):
            import session as SESSION
            message = SESSION.incoming_authorisation(TOWER_CHAIN, 1, self.own_key())
            auths.append({"validator_address": self.addresses[i],
                          "signature": SESSION.sign_statement(R.keygen_from_seed(roster_seed(i)), message)})
        self.m.check_incoming_quorum({"seats_height": self.HEIGHT, "incoming_authorisations":
                                      [{k: a[k] for k in ("validator_address", "signature")} for a in auths]},
                                     1, self.own_key())


class MemberReKeyTest(MemberAuthoriseTest):
    """Rule rekey, provenance: a seat holder of e''s committee authorises only its own
    committee's key for e', over the SDK's re-key authorisation bytes; the producer
    (rekey_block.py) emits a block only when the verifier would accept its authorisations."""

    VECTOR_REANCHOR = ("636f72652f72652d616e63686f722f76320009636f72652d746573740000000000000007"
                       "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f0002aabb")
    VECTOR_AUTH = ("636f72652f72652d6b65792d617574686f7269736174696f6e2f76310009636f72652d74657374"
                   "0000000000000007" + "09" * 32 + "0002aabb000000020003010203")

    def test_the_bytes_match_the_sdk_vectors(self):
        # the same hex is asserted in tests/pos_reanchor.rs against pos::message
        import session as SESSION
        self.assertEqual(SESSION.reanchor_message("core-test", 7, bytes(range(32)), b"\xaa\xbb").hex(),
                         self.VECTOR_REANCHOR)
        statement = SESSION.rekey_authorisation_message("core-test", 7, bytes([9]) * 32, b"\xaa\xbb")
        self.assertEqual(SESSION.rekey_authorisation_payload(statement, 2, b"\x01\x02\x03").hex(),
                         self.VECTOR_AUTH)

    def rekey(self, **change):
        return self.m.authorise_rekey({"epoch": 0, "effective_epoch": 1,
                                       "new_public_key": self.own_key().hex(), **change})

    def test_a_member_authorises_its_own_key_for_its_index(self):
        import session as SESSION
        import rekey_block as RB
        reply = self.rekey()
        statement, holder, signature = RB.parse_payload(bytes.fromhex(reply["payload"]))
        self.assertEqual(statement, SESSION.rekey_authorisation_message(
            TOWER_CHAIN, 1, bytes.fromhex("ab" * 32), self.own_key()))
        self.assertEqual(holder, 0)
        self.assertTrue(SESSION.verify_statement(self.m.roster_key["public_key"], statement, signature.hex()))

    def test_authorise_rekey_refusals(self):
        for change, pattern in (({"new_public_key": self.new_key.hex()}, "not this member's own key"),
                                ({"effective_epoch": 2}, "set up for index 1, not e' = 2"),
                                ({"new_public_key": "zz"}, "new_public_key")):
            with self.subTest(change=change):
                before = tree_digest(self.m.state_root)
                with self.assertRaisesRegex(M.Refused, pattern):
                    self.rekey(**change)
                self.assertEqual(tree_digest(self.m.state_root), before)
        state = self.m.load(0)
        del state["key_setup"]["run_id"]
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "no recorded run id"):
            self.rekey()

    def test_authorise_rekey_is_a_member_command(self):
        self.assertIn("authorise-rekey", M.COMMANDS)

    def replies(self, who, run="ab" * 32, key=None):
        import session as SESSION
        key = key or self.own_key()
        out = []
        for i in who:
            statement = SESSION.rekey_authorisation_message(TOWER_CHAIN, 1, bytes.fromhex(run), key)
            sig = bytes.fromhex(SESSION.sign_statement(R.keygen_from_seed(roster_seed(i)), statement))
            out.append({"run_id": run, "payload": SESSION.rekey_authorisation_payload(statement, i, sig).hex()})
        return out

    def produce(self, replies):
        import rekey_block as RB
        state = self.m.load(0)
        roster = {a.upper(): R.keygen_from_seed(roster_seed(i))["public_key"]
                  for i, a in enumerate(self.addresses)}
        return RB.build(TOWER_CHAIN, 1, b"lost", self.own_key(), state["seat_vector"]["seats"], roster, replies)

    def test_the_producer_emits_a_block_from_more_than_half_the_seats(self):
        import session as SESSION
        n = len(self.m.load(0)["seat_vector"]["seats"])
        need = n // 2 + 1
        payloads = self.produce([self.rekey()] + self.replies(range(1, need)))
        self.assertEqual(payloads[0], SESSION.reanchor_message(
            TOWER_CHAIN, 1, hashlib.sha3_256(b"lost").digest(), self.own_key()))
        self.assertEqual(len(payloads), 1 + need)

    def test_the_producer_refuses_what_the_verifier_would(self):
        import rekey_block as RB
        n = len(self.m.load(0)["seat_vector"]["seats"])
        half = n // 2
        bad_sig = self.replies([1])[0]
        raw = bytearray(bytes.fromhex(bad_sig["payload"]))
        raw[-1] ^= 1
        cases = [("too few", self.replies(range(half)), "more than half needed"),
                 ("bad signature", [{**bad_sig, "payload": raw.hex()}], "does not verify"),
                 ("another key", self.replies([1], key=self.new_key), "another chain, index, run or key"),
                 ("split runs", self.replies(range(half)) + self.replies(range(half, n), run="cd" * 32),
                  "more than half needed")]  # each run holds at most half
        for what, replies, pattern in cases:
            with self.subTest(what), self.assertRaisesRegex(RB.RekeyError, pattern):
                self.produce(replies)


class MemberReadyTest(IncomingQuorumTest):
    """Relay-free setup (gap 1): once its compile is done, an incoming member signs a "ready"
    item with its roster key: chain id, MPC epoch, change boundary, its address, the phase and
    attempt, its own node's height, its manifest hash and the phase's program hash. Every
    member runs the phase at the first setup window after the latest ready item."""

    def staged(self, stage, compiled=("coin",)):
        state = self.m.load(0)
        state.update(stage=stage, manifest_sha256="ab" * 32,
                     compiled={self.m.name(p)[0]: f"hash-{p}" for p in compiled})
        self.m.save(state)

    def test_a_compiled_member_signs_its_ready_item(self):
        import session as SESSION
        self.staged("installed")
        item = self.m.ready({"epoch": 0, "phase": "coin", "attempt": 0})
        self.assertEqual({k: item[k] for k in ("chain_id", "epoch", "seats_height", "validator_address", "phase",
                                               "attempt", "height", "manifest_sha256", "program_hash")},
                         {"chain_id": TOWER_CHAIN, "epoch": 0, "seats_height": self.HEIGHT,
                          "validator_address": self.addresses[0], "phase": "coin", "attempt": 0,
                          "height": self.HEIGHT + 2, "manifest_sha256": "ab" * 32, "program_hash": "hash-coin"})
        self.assertTrue(SESSION.verify_statement(self.m.roster_key["public_key"], SESSION.ready_statement(item),
                                                 item["signature"]))
        other = dict(item, height=item["height"] + 1)
        self.assertFalse(SESSION.verify_statement(self.m.roster_key["public_key"], SESSION.ready_statement(other),
                                                  item["signature"]))

    def test_ready_refusals(self):
        for stage, compiled, req, pattern in (
                ("installed", (), {"phase": "coin", "attempt": 0}, "not compiled"),
                ("coined", ("coin",), {"phase": "coin", "attempt": 0}, "stage coined"),
                ("installed", ("coin",), {"phase": "keygen", "attempt": 0}, "stage installed"),
                ("installed", ("coin",), {"phase": "a", "attempt": 0}, "phase"),
                ("installed", ("coin",), {"phase": "coin", "attempt": -1}, "attempt")):
            with self.subTest(stage=stage, req=req):
                self.staged(stage, compiled)
                with self.assertRaisesRegex(M.Refused, pattern):
                    self.m.ready({"epoch": 0, **req})

    def test_ready_is_a_member_command(self):
        self.assertIn("ready", M.COMMANDS)


@unittest.skipUnless(CLI.exists(), f"{CLI} not built (cargo build --all-features --bins)")
class AttestedProgramsTest(unittest.TestCase):
    """P2-R75 (amends P2-R56): under dytallix finality a member that does not compile runs a
    precompiled program only if roster-key attestations from compiling members holding more than
    half of the seats (more than t of 2t + 1, so one is honest) name the hash it computed, each over (chain id, MPC epoch, program, rho,
    hash); disagreement, a bad, duplicate or unseated attester, or too little stake refuses.
    Fixtures: four validators, one seat each at S = 4."""

    NAME, HEIGHT, EPOCH_LENGTH = IncomingQuorumTest.NAME, IncomingQuorumTest.HEIGHT, IncomingQuorumTest.EPOCH_LENGTH
    setUp = IncomingQuorumTest.setUp

    def statement(self, prog="p", digest="h1", epoch=0, rho=None, chain=TOWER_CHAIN):
        import session as SESSION
        state = self.m.load(0)
        return SESSION.program_statement(chain, epoch, prog, rho if rho is not None else state["rho"], digest)

    def attest(self, i, digest="h1", **kw):
        import session as SESSION
        sig = SESSION.sign_statement(R.keygen_from_seed(roster_seed(i)), self.statement(digest=digest, **kw))
        return {"validator_address": self.addresses[i], "programs": {"p": {"hash": digest, "signature": sig}}}

    def verify(self, attestations, digest="h1"):
        return self.m.verify_attested(self.m.load(0), "p", digest, attestations)

    def test_compiled_programs_are_attested_with_the_roster_key(self):
        import session as SESSION
        out = self.m.attest_programs(self.m.load(0), {"p": "h1"})
        self.assertEqual(out["validator_address"], self.addresses[0])
        self.assertTrue(SESSION.verify_statement(R.keygen_from_seed(roster_seed(0))["public_key"],
                                                 self.statement(), out["programs"]["p"]["signature"]))

    def test_more_than_half_of_the_seats_accepts(self):
        self.verify([self.attest(1), self.attest(2), self.attest(3)])  # 3 of 4 seats

    def test_half_or_less_refuses(self):
        # 2 of 4 is more than 1/3 (the old rule) but could be two corrupt seats when t of 2t + 1
        # may be corrupt, so no attester need be honest
        for k in (1, 2):
            with self.subTest(k), self.assertRaisesRegex(M.Refused, f"{k} of 4 seats; more than half"):
                self.verify([self.attest(i) for i in range(1, k + 1)])

    def test_t_of_2t_plus_1_refuses_and_t_plus_1_accepts(self):
        state = self.m.load(0)
        state["seat_vector"]["seats"] = state["seat_vector"]["seats"][:3]  # n = 3, t = 1
        self.m.save(state)
        with self.assertRaisesRegex(M.Refused, "1 of 3 seats"):
            self.verify([self.attest(1)])
        self.verify([self.attest(1), self.attest(2)])

    def test_any_disagreement_refuses(self):
        with self.assertRaisesRegex(M.Refused, "attests a different hash"):
            self.verify([self.attest(1), self.attest(2), self.attest(3, digest="h2")])

    def test_bad_misdirected_duplicate_or_unseated_attestations_refuse(self):
        cases = [("bad signature", [self.attest(1), {**self.attest(2), "programs": {"p": {
                     "hash": "h1", "signature": "00" * 3309}}}], "does not verify"),
                 ("another epoch", [self.attest(1), self.attest(2, epoch=1)], "does not verify"),
                 ("another rho", [self.attest(1), self.attest(2, rho="22" * 32)], "does not verify"),
                 ("another chain", [self.attest(1), self.attest(2, chain="other")], "does not verify"),
                 ("duplicate", [self.attest(1), self.attest(1)], "attests twice"),
                 ("unseated", [self.attest(1), {**self.attest(2), "validator_address": "%040X" % 1}],
                  "holds no seat"),
                 ("not a list", {"x": 1}, "attestations"),
                 ("malformed", [{"validator_address": 5}], "malformed")]
        for what, attestations, pattern in cases:
            with self.subTest(what), self.assertRaisesRegex(M.Refused, pattern):
                self.verify(attestations)

    def test_a_dytallix_member_may_be_configured_precompiled(self):
        cfg = json.loads(self.m.config_path.read_text())
        cfg["precompiled"] = "pre"
        self.m.config_path.write_text(json.dumps(cfg))
        M.Member(self.m.config_path)  # P2-R75: allowed; prepare demands the attestations

    def test_prepare_takes_a_precompiled_program_only_with_attestations(self):
        self.m.cfg["precompiled"] = "pre"
        state = self.m.load(0)
        state["stage"] = "coined"
        self.m.save(state)
        self.m.make_work(0)
        prog = self.m.name("keygen")[0]

        def take(work, name, stamp):
            (work / "Programs" / "Schedules").mkdir(parents=True, exist_ok=True)
            (work / "Programs" / "Schedules" / f"{name}.stamp").write_text(stamp)
        with mock.patch.object(self.m, "take_precompiled", side_effect=take), \
                mock.patch.object(M, "program_hash", return_value="h1"), \
                mock.patch.object(M.subprocess, "run") as compiled:
            with self.assertRaisesRegex(M.Refused, "attestations"):
                self.m.prepare({"epoch": 0, "phases": ["keygen"]})
            self.assertNotIn(prog, self.m.load(0).get("compiled", {}))
            good = [self.attest(i) for i in (1, 2, 3)]  # 3 of 4 seats, more than half
            for a in good:
                a["programs"] = {prog: a["programs"]["p"]}
                a["programs"][prog]["signature"] = __import__("session").sign_statement(
                    R.keygen_from_seed(roster_seed(self.addresses.index(a["validator_address"]))),
                    self.statement(prog=prog))
            reply = self.m.prepare({"epoch": 0, "phases": ["keygen"], "attestations": good})
            compiled.assert_not_called()  # it never compiled: it verified what it was given
        self.assertEqual(reply["programs"], {prog: "h1"})
        self.assertEqual(self.m.load(0)["compiled"][prog], "h1")

    def test_prepare_compiles_a_from_its_own_rho_whatever_the_request_carries(self):
        # member-side duty (route note P10'): A is expanded from the rho this member stored
        # from the coin MPC's opening; a rho or a_hat in the request is not used
        state = self.m.load(0)
        state["stage"] = "coined"
        self.m.save(state)
        self.m.make_work(0)
        with mock.patch.object(M, "program_hash", return_value="h1"), mock.patch.object(M.subprocess, "run"):
            self.m.prepare({"epoch": 0, "phases": ["keygen"], "rho": "ab" * 32, "a_hat": [[[0]]]})
        public = self.m.work(0) / "Programs" / "Public-Input" / "mldsa65_committee_public.json"
        self.assertEqual(json.loads(public.read_text()), {"a_hat": R.expand_a(bytes.fromhex(state["rho"]))})

    def test_prepare_by_a_compiling_member_attests(self):
        state = self.m.load(0)
        state["stage"] = "coined"
        self.m.save(state)
        self.m.make_work(0)
        prog = self.m.name("keygen")[0]
        with mock.patch.object(M, "program_hash", return_value="h1"), mock.patch.object(M.subprocess, "run"):
            reply = self.m.prepare({"epoch": 0, "phases": ["keygen"]})
        self.assertEqual(reply["attestations"]["validator_address"], self.addresses[0])
        self.assertEqual(reply["attestations"]["programs"][prog]["hash"], "h1")


class RelayAttestationsTest(unittest.TestCase):
    """P2-R75: the relay carries the compiling members' attestations to the members that run
    precompiled programs (they refuse prepare without them), then compares every hash."""

    def committee(self, behaviours):
        import members as MS

        class Transport:
            def __init__(self, i):
                self.i, self.requests = i, []

            def call(self, command, req, timeout=None):
                self.requests.append(dict(req))
                return behaviours[self.i](req)

            def __repr__(self):
                return f"member({self.i})"

        c = MS.MemberCommittee.__new__(MS.MemberCommittee)
        c.members, c.serial_prepare, c.epoch, c.compiled, c.phase_timeout = \
            [Transport(i) for i in range(len(behaviours))], False, 0, {}, 60
        return c

    def test_attestations_reach_the_precompiled_members(self):
        import members as MS
        att = {"validator_address": "A", "programs": {"p": {"hash": "h", "signature": "s"}}}

        def compiler(req):
            return {"programs": {"p": "h"}, "attestations": att}

        def precompiled(req):
            if not req.get("attestations"):
                raise MS.MemberError("member(1) prepare: Refused: precompiled p: no attestations (P2-R75)")
            return {"programs": {"p": "h"}, "precompiled": True}
        c = self.committee([compiler, precompiled, compiler])
        c.compile(None, [("keygen", "random")])
        self.assertEqual(c.members[1].requests[-1]["attestations"], [att, att])
        self.assertEqual(c.compiled, {"p": "h"})

    def test_other_refusals_and_disagreeing_hashes_still_fail(self):
        import members as MS

        def broken(req):
            raise MS.MemberError("member(1) prepare: Refused: keygen needs the coin first")
        with self.assertRaisesRegex(MS.MemberError, "coin first"):
            self.committee([lambda r: {"programs": {"p": "h"}}, broken]).compile(None, [("keygen", "random")])
        with self.assertRaisesRegex(MS.MemberError, "different"):
            self.committee([lambda r: {"programs": {"p": "h"}},
                            lambda r: {"programs": {"p": "x"}}]).compile(None, [("keygen", "random")])


class EnrollSeatsTest(unittest.TestCase):
    """P2-R66: under dytallix finality a member enrolls only with the boundary height whose
    validator set (on its own node) fixes the committee's seats, and only if that apportionment
    is exactly its configured one; the vector is stored for the stale-seat check."""

    NAME, HEIGHT = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        # the chain's key schedule: nothing certified, the current key from epoch 0, none
        # pending, so index HEIGHT / EPOCH_LENGTH = 1 is the one scheduled next (Rule admit)
        self.tower = {"last_certified_epoch": None}
        self.keys = {"current_effective_epoch": 0, "pending": None}
        self.node = StubNode(self.NAME, self.HEIGHT, self.tower, self.keys)
        self.addCleanup(self.node.close)

    def member(self, powers=(1, 1, 1, 1), seats=4, index=0):
        return make_member(self.dir.name, index, list(powers), seats, roster=True, finality="dytallix",
                           certificate_version=2, chain_id=TOWER_CHAIN, rpc=self.node.url,
                           latagg_checkpoint=str(CLI), epoch_length=DytallixFinalityTest.EPOCH_LENGTH,
                           validator_address=fixture_address(self.NAME, index))

    def test_enroll_stores_the_chain_seat_vector(self):
        m = self.member(index=2)
        m.enroll({"epoch": 0, "seats_height": self.HEIGHT})
        self.assertEqual(m.load(0)["seat_vector"], fixture_seat_vector(self.NAME, self.HEIGHT, index=2))

    def test_enroll_needs_seats_height(self):
        m = self.member()
        for req in ({"epoch": 0}, {"epoch": 0, "seats_height": -1}, {"epoch": 0, "seats_height": "7"}):
            with self.subTest(req), self.assertRaisesRegex(M.Refused, "seats_height"):
                m.enroll(req)
        self.assertEqual(m.load(0)["stage"], "new")

    def test_enroll_refuses_a_configured_allocation_the_chain_does_not_give(self):
        m = self.member(powers=(2, 1, 1, 1), seats=5)  # configured 2,1,1,1; chain at S = 5: 1,1,1,1
        with self.assertRaisesRegex(M.Refused, "not this member's configured allocation"):
            m.enroll({"epoch": 0, "seats_height": self.HEIGHT})
        self.assertEqual(m.load(0)["stage"], "new")
        self.assertFalse(m.epoch_dir(0).exists() and any(m.epoch_dir(0).iterdir()))

    def test_enroll_refuses_parties_the_chain_gives_another_validator(self):
        m = make_member(self.dir.name, 0, [1, 1, 1, 1], 4, roster=True, finality="dytallix",
                        certificate_version=2, chain_id=TOWER_CHAIN, rpc=self.node.url,
                        latagg_checkpoint=str(CLI), epoch_length=DytallixFinalityTest.EPOCH_LENGTH,
                        validator_address=fixture_address(self.NAME, 2))  # counts agree, seat 2 is not party 0
        with self.assertRaisesRegex(M.Refused, r"parties \[2\]\) is not this member's configured"):
            m.enroll({"epoch": 0, "seats_height": self.HEIGHT})

    def test_enroll_refuses_an_unreachable_node(self):
        m = self.member()
        self.node.close()
        with self.assertRaisesRegex(M.Refused, "node RPC"):
            m.enroll({"epoch": 0, "seats_height": self.HEIGHT})

    def test_committee_sends_seats_height_to_every_member(self):
        import members as MS
        c = MS.MemberCommittee.__new__(MS.MemberCommittee)
        sent = []
        c.seats_height = 21
        c.call_all = lambda command, request: sent.append((command, request)) or (_ for _ in ()).throw(
            MS.MemberError("stop"))
        with self.assertRaises(MS.MemberError):
            c.enroll()
        self.assertEqual(sent, [("enroll", {"seats_height": 21})])

    def test_scheduler_ties_seats_height_to_dytallix(self):
        for extra in ([], ["--seats-height", "-1"]):
            p = subprocess.run([sys.executable, str(SCRIPTS / "run_committee_signing.py"), "--members", "m.json",
                                "--parties", "4", "--finality", "dytallix", "--service-dir", self.dir.name,
                                "--chain-id", "c", "--epoch", "1", *extra], capture_output=True, text=True)
            self.assertEqual(p.returncode, 2)
            self.assertIn("--seats-height H (H >= 0) goes with --finality dytallix", p.stderr)
        p = subprocess.run([sys.executable, str(SCRIPTS / "run_committee_signing.py"), "--members", "m.json",
                            "--parties", "4", "--service-dir", self.dir.name, "--chain-id", "c", "--epoch", "1",
                            "--seats-height", "7"], capture_output=True, text=True)
        self.assertEqual(p.returncode, 2)
        self.assertIn("--seats-height H (H >= 0) goes with --finality dytallix", p.stderr)


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveMissingMemberTest(unittest.TestCase):
    """Task 8a step 2: each member launches exactly its own parties with -N n, and every
    party connects to all n, so one absent seat holder means no attempt at all. The present
    members' parties time out and nothing advances (real MP-SPDZ, n = 4, one member absent)."""

    def test_missing_party_aborts_within_timeout(self):
        import members as MS
        with tempfile.TemporaryDirectory() as tmp:
            d, port = pathlib.Path(tmp) / "m", 20000 + secrets.randbelow(80) * 100
            subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers", "1,1,1,1",
                            "--seats", "4", "--mpspdz", MPSPDZ_DIR, "--ports", f"{port}-{port + 4000}"],
                           check=True, capture_output=True)
            committee = MS.MemberCommittee(d / "members.json", 4, 0, port, port + 4000, phase_timeout=20)
            committee.enroll()
            committee.compile(None, [("coin", "random")])
            committee.members = committee.members[:3]  # member 3 (seat 3) never starts its party
            start = time.time()
            replies = committee.call_all("run", {"phase": "coin", "slot": committee.next_slot(), "timeout_s": 20})
            self.assertLess(time.time() - start, 300)
            parties = [v for r in replies for v in r["parties"].values()]
            self.assertEqual(len(parties), 3)
            for party in parties:
                self.assertNotEqual(party["code"], 0)
                self.assertIn("phase timed out", party["stderr"])  # waiting on seat 3, then killed
            self.assertEqual([r["stage"] for r in committee.call_all("status", {})], ["installed"] * 3)


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveDytallixCommitteeTest(unittest.TestCase):
    """Task 5 step 5, live: four separated dytallix members (real MP-SPDZ, malicious-with-abort,
    dealerless, n = 4, the fixture's set; P2-R66) check the fixture block on their node, sign, and each submits the
    certificate through it. The scheduler only triggers: it holds no chain data."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def test_members_sign_and_submit_the_certificate_themselves(self):
        expected = cli_message(self.NAME, 1, self.HEIGHT)
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False,
                 "epoch_length": self.EPOCH_LENGTH, "key_id_hex": "",
                 "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 0, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        node = StubNode(self.NAME, self.HEIGHT, tower, keys)
        self.addCleanup(node.close)
        node.raw["broadcast_tx_sync"] = json.dumps(
            {"jsonrpc": "2.0", "id": -1, "result": {"code": 0, "log": "", "hash": "AA"}}).encode()
        with tempfile.TemporaryDirectory() as tmp:
            d, port = pathlib.Path(tmp) / "m", 20000 + secrets.randbelow(80) * 100
            addresses = ",".join(fixture_address(self.NAME, i) for i in range(4))  # P2-R66: the node's set
            subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers", "1,1,1,1",
                            "--seats", "4", "--mpspdz", MPSPDZ_DIR, "--ports", f"{port}-{port + 4000}",
                            "--finality", "dytallix", "--chain-id", TOWER_CHAIN, "--rpc", node.url,
                            "--epoch-length", str(self.EPOCH_LENGTH), "--validator-addresses", addresses],
                           check=True, capture_output=True)
            svc, log = d / "svc", d / "service.log"
            log_file = log.open("w")
            self.addCleanup(log_file.close)
            proc = subprocess.Popen(
                [sys.executable, str(SCRIPTS / "run_committee_signing.py"), "--members", str(d / "members.json"),
                 "--parties", "4", "--service-dir", str(svc), "--chain-id", TOWER_CHAIN, "--epoch", "0",
                 "--finality", "dytallix", "--seats-height", str(self.HEIGHT),
                 "--service-idle-timeout", "1800", "--report", str(d / "report.json")],
                stdout=log_file, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                deadline = time.time() + 3600
                while not (svc / "public_key.hex").exists():
                    self.assertIsNone(proc.poll(), log.read_text()[-2000:])
                    self.assertLess(time.time(), deadline)
                    time.sleep(2)
                pk = bytes.fromhex((svc / "public_key.hex").read_text().strip())
                tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk).hexdigest()
                (svc / "inbox" / "000-checkpoint.json").write_text(json.dumps(
                    {"type": "checkpoint", "epoch": 1, "height": self.HEIGHT, "block_hash": expected["block_hash"],
                     "digest": expected["vote_root"], "message": expected["message"]}))
                while not (svc / "out" / "000-checkpoint.json").exists():
                    self.assertIsNone(proc.poll(), log.read_text()[-2000:])
                    self.assertLess(time.time(), deadline)
                    time.sleep(2)
                (svc / "stop").write_text("")
                proc.wait(timeout=600)
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, 9)
            entry = json.loads((svc / "out" / "000-checkpoint.json").read_text())
            report = json.loads((d / "report.json").read_text())
            self.assertTrue(entry["accepted"], entry)
            self.assertTrue(entry["members_signatures_agree"])
            self.assertEqual([o["outcome"] for o in entry["submitted"]], ["admitted"] * 4)
            self.assertTrue(report["ok"], report)
            self.assertFalse((svc / "out" / "000-checkpoint.cert").exists())  # the scheduler built none
            txs = [q["tx"] for path, q in node.seen if path == "/broadcast_tx_sync"]
            self.assertEqual(len(txs), 4)
            self.assertEqual(len(set(txs)), 1)  # every member sent the same certificate bytes
            cert = base64.b64decode(json.loads(bytes.fromhex(txs[0][2:]))["envelope_base64"])
            self.assertEqual(len(cert), 3422)
            self.assertEqual(cert[81:113], hashlib.sha3_256(pk).digest())
            # the CLI that members use verifies it under the committee key
            out = subprocess.run([str(CLI), "dytallix-assemble-certificate", "--chain-id", TOWER_CHAIN,
                                  "--epoch", "1", "--height", str(self.HEIGHT), "--block-hash", cert[17:49].hex(),
                                  "--digest", cert[49:81].hex(), "--public-key", pk.hex(),
                                  "--signature", cert[113:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(json.loads(out.stdout)["encoded_hex"], cert.hex())


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveCoordinatorFreeTest(unittest.TestCase):
    """Task 9 step 4c (P2-R70), live: keygen through the relay (setup), then four members each
    driven by its own daemon attempt (tower_certifier.MemberAttempt), in parallel, with no
    scheduler: each checks its self-derived request on its own node, runs phases on the slots
    it derives, and submits; every member sends the same certificate."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def test_members_sign_without_a_scheduler(self):
        import threading
        import members as MS
        import tower_certifier as TC
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False,
                 "epoch_length": self.EPOCH_LENGTH, "key_id_hex": "",
                 "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 0, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        node = StubNode(self.NAME, self.HEIGHT, tower, keys)
        self.addCleanup(node.close)
        node.raw["broadcast_tx_sync"] = json.dumps(
            {"jsonrpc": "2.0", "id": -1, "result": {"code": 0, "log": "", "hash": "AA"}}).encode()
        with tempfile.TemporaryDirectory() as tmp:
            d, port = pathlib.Path(tmp) / "m", 20000 + secrets.randbelow(80) * 100
            subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers", "1,1,1,1",
                            "--seats", "4", "--mpspdz", MPSPDZ_DIR, "--ports", f"{port}-{port + 4000}",
                            "--finality", "dytallix", "--chain-id", TOWER_CHAIN, "--rpc", node.url,
                            "--epoch-length", str(self.EPOCH_LENGTH), "--validator-addresses",
                            ",".join(fixture_address(self.NAME, i) for i in range(4))],
                           check=True, capture_output=True)
            relay = MS.MemberCommittee(d / "members.json", 4, 0, port, port + 4000, phase_timeout=1800,
                                       seats_height=self.HEIGHT)
            key, _ = relay.dealerless_keygen()  # setup: the relay carries roster-signed statements only
            pk = key["public_key"]
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk).hexdigest()
            results, errors = [None] * 4, []
            # attempt k's window starts at h + 2 + k B (B = attempt_blocks, pinned in member.json):
            # the stub node's head moves to each window start once all four are ready for it
            blocks = json.loads((d / "member-0.json").read_text())["attempt_blocks"]
            ready = threading.Barrier(4, timeout=3600, action=lambda: None)

            def daemon(i):
                try:
                    attempt = TC.MemberAttempt(M.Member(d / f"member-{i}.json"), mpc_epoch=0,
                                               epoch_length=self.EPOCH_LENGTH, height=lambda: node.latest)
                    for k in range(24):
                        if ready.wait() == 0:
                            node.latest = self.HEIGHT + 2 + k * blocks
                        ready.wait()
                        if attempt(1, keys["current_key_id_hex"]):
                            results[i] = True
                            return
                    results[i] = False
                except Exception as e:  # noqa: BLE001 - reported below
                    errors.append(f"member {i}: {type(e).__name__}: {e}")
                    ready.abort()

            t0 = time.time()
            threads = [threading.Thread(target=daemon, args=(i,)) for i in range(4)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            print(f"\nlive coordinator-free: {time.time() - t0:.0f} s after keygen", file=sys.stderr)
            self.assertEqual(errors, [])
            self.assertEqual(results, [True] * 4)
            txs = [q["tx"] for path, q in node.seen if path == "/broadcast_tx_sync"]
            self.assertEqual(len(txs), 4)
            self.assertEqual(len(set(txs)), 1)  # every member sent the same certificate bytes
            cert = base64.b64decode(json.loads(bytes.fromhex(txs[0][2:]))["envelope_base64"])
            self.assertEqual(cert[81:113], hashlib.sha3_256(pk).digest())
            out = subprocess.run([str(CLI), "dytallix-assemble-certificate", "--chain-id", TOWER_CHAIN,
                                  "--epoch", "1", "--height", str(self.HEIGHT), "--block-hash", cert[17:49].hex(),
                                  "--digest", cert[49:81].hex(), "--public-key", pk.hex(),
                                  "--signature", cert[113:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(json.loads(out.stdout)["encoded_hex"], cert.hex())


def max_rss_bytes(err_text):
    """Peak RSS of one party from its /usr/bin/time output (-l: bytes; -v: kbytes), or 0."""
    import re
    found = re.search(r"(\d+)\s+maximum resident set size", err_text)
    if found:
        return int(found.group(1))
    found = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", err_text)
    return int(found.group(1)) * 1024 if found else 0


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveBatchesTest(unittest.TestCase):
    """Batches (proposed P2-R89), live: LiveCoordinatorFreeTest's four daemons at S = 1, with
    batches = 2: both batches of a window run at once on their own ports, each member takes the
    lowest clean accepting batch, and every member sends the same certificate. With batches = 1
    it is the baseline for time and peak RSS per member."""

    NAME, HEIGHT, EPOCH_LENGTH = DytallixFinalityTest.NAME, DytallixFinalityTest.HEIGHT, \
        DytallixFinalityTest.EPOCH_LENGTH

    def test_one_batch_baseline(self):
        self.sign(1)

    def test_two_batches(self):
        self.sign(2)

    def sign(self, batches):
        import threading
        import members as MS
        import tower_certifier as TC
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False,
                 "epoch_length": self.EPOCH_LENGTH, "key_id_hex": "",
                 "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 0, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        node = StubNode(self.NAME, self.HEIGHT, tower, keys)
        self.addCleanup(node.close)
        node.raw["broadcast_tx_sync"] = json.dumps(
            {"jsonrpc": "2.0", "id": -1, "result": {"code": 0, "log": "", "hash": "AA"}}).encode()
        intervals, lock = [], threading.Lock()
        start, collect = M.Member.start, M.Member.collect

        def timed_start(member, work, *args):
            started = start(member, work, *args)
            with lock:
                intervals.append({"member": member.index, "work": pathlib.Path(work).name, "t0": started[2]})
            return started

        def timed_collect(member, started, timeout):
            result = collect(member, started, timeout)
            with lock:
                next(i for i in intervals if i["t0"] == started[2])["t1"] = time.time()
            return result

        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(M.Member, "start", timed_start), \
                mock.patch.object(M.Member, "collect", timed_collect):
            d, port = pathlib.Path(tmp) / "m", 20000 + secrets.randbelow(80) * 100
            subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers", "1,1,1,1",
                            "--seats", "4", "--mpspdz", MPSPDZ_DIR, "--ports", f"{port}-{port + 4000}",
                            "--finality", "dytallix", "--chain-id", TOWER_CHAIN, "--rpc", node.url,
                            "--epoch-length", str(self.EPOCH_LENGTH), "--batches", str(batches),
                            "--validator-addresses", ",".join(fixture_address(self.NAME, i) for i in range(4))],
                           check=True, capture_output=True)
            relay = MS.MemberCommittee(d / "members.json", 4, 0, port, port + 4000, phase_timeout=1800,
                                       seats_height=self.HEIGHT)
            t_keygen = time.time()
            key, _ = relay.dealerless_keygen()
            t_keygen = time.time() - t_keygen
            pk = key["public_key"]
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk).hexdigest()
            results, errors = [None] * 4, []
            blocks = json.loads((d / "member-0.json").read_text())["attempt_blocks"]
            ready = threading.Barrier(4, timeout=3600, action=lambda: None)

            def daemon(i):
                try:
                    attempt = TC.MemberAttempt(M.Member(d / f"member-{i}.json"), mpc_epoch=0,
                                               epoch_length=self.EPOCH_LENGTH, height=lambda: node.latest)
                    for k in range(24):
                        if ready.wait() == 0:
                            node.latest = self.HEIGHT + 2 + k * blocks
                        ready.wait()
                        if attempt(1, keys["current_key_id_hex"]):
                            results[i] = True
                            return
                    results[i] = False
                except Exception as e:  # noqa: BLE001 - reported below
                    errors.append(f"member {i}: {type(e).__name__}: {e}")
                    ready.abort()

            t0 = time.time()
            threads = [threading.Thread(target=daemon, args=(i,)) for i in range(4)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            wall = time.time() - t0
            self.assertEqual(errors, [])
            self.assertEqual(results, [True] * 4)
            txs = [q["tx"] for path, q in node.seen if path == "/broadcast_tx_sync"]
            self.assertEqual(len(txs), 4)
            self.assertEqual(len(set(txs)), 1)  # every member sent the same certificate bytes
            cert = base64.b64decode(json.loads(bytes.fromhex(txs[0][2:]))["envelope_base64"])
            self.assertEqual(cert[81:113], hashlib.sha3_256(pk).digest())
            requests = [M.Member(d / f"member-{i}.json").load(0)["requests"]["tower-1"] for i in range(4)]
            self.assertEqual(len({r["signature"] for r in requests}), 1)
            # RSS per member: per phase, the sum over its batches' parties of the last run's peak
            rss = []
            for i in range(4):
                m = M.Member(d / f"member-{i}.json")
                per_phase = []
                for phase in ("a", "b"):
                    prog = m.name(phase)[0]
                    per_phase.append(sum(max_rss_bytes((m.batch_work(0, j) / "logs" / f"{prog}-P{p}.err").read_text())
                                         for j in range(batches) for p in m.parties))
                rss.append(max(per_phase))
            signing = [i for i in intervals if i["t0"] >= t0]
            summary = {"batches": batches, "keygen_s": round(t_keygen), "signing_s": round(wall),
                       "attempts": [r["attempts"] for r in requests],
                       "batch_outcomes": requests[0].get("batch_outcomes"),
                       "peak_rss_mb_per_member": [round(x / 2 ** 20) for x in rss]}
            print(f"\nlive batches={batches}: {json.dumps(summary)}", file=sys.stderr)
            if batches == 1:
                return
            m0 = M.Member(d / "member-0.json")
            # two batches per window, on distinct port blocks, run at once
            for i in range(4):
                log = [json.loads(line) for line in
                       (M.Member(d / f"member-{i}.json").epoch_dir(0) / "ports.log").read_text().splitlines()]
                signing_rows = [e for e in log if e["slot"] >= TC.SLOT_BASE]
                by_slot = {}
                for e in signing_rows:
                    by_slot.setdefault(e["slot"], []).append(e)
                self.assertTrue(by_slot)
                for slot, rows in by_slot.items():
                    self.assertEqual(sorted(e["batch"] for e in rows), [0, 1], slot)
                    self.assertEqual(len({e["port_base"] for e in rows}), 2, slot)
            for i in range(4):
                mine = sorted((x for x in signing if x["member"] == i), key=lambda x: x["t0"])
                for b0, b1 in zip(mine[::2], mine[1::2]):  # a window's batches: started together
                    self.assertEqual({b0["work"], b1["work"]}, {"mp-spdz", "mp-spdz-batch-1"})
                    self.assertLess(b1["t0"], b0["t1"])
                    self.assertLess(b0["t0"], b1["t1"])
            # independent randomness: the last phase a opened different c~ in the two batches
            prog_a = m0.name("a")[0]
            opened = [(m0.batch_work(0, j) / "logs" / f"{prog_a}-P{m0.parties[0]}.out").read_text() for j in (0, 1)]
            ctildes = [[line for line in text.splitlines() if line.startswith("ctilde_byte")] for text in opened]
            self.assertTrue(all(ctildes))
            self.assertNotEqual(ctildes[0], ctildes[1])
            # deterministic choice: every member took the same batch, the lowest clean accepting one
            outcomes = [r["batch_outcomes"] for r in requests]
            self.assertEqual(len({json.dumps(o, sort_keys=True) for o in outcomes}), 1)
            last = outcomes[0][-1]
            self.assertIsNotNone(last["batch"])
            self.assertEqual(last["batch"], min(int(j) for j, x in last["accept_index"].items() if x))
            self.assertTrue(all(x is not None for x in last["accept_index"].values()))


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveDytallixRotationTest(unittest.TestCase):
    """Task 6 step 5, live (Mac, n = 4, no delay): members_dev with dytallix finality and the dev
    node (dev_node.py). Keygen A (MPC epoch 0), keygen B (MPC epoch 1); A's members sign the
    rotation to B (incoming_epoch 1) and each submits it. Checked offline: 5,302 B, the
    signature verifies under A over the dytallix-rotation-message bytes, the new key is B.
    Chain admission is Task 9's Docker e2e."""

    def start(self, d, svc, epoch, log, seats_height=7):
        log_file = log.open("w")
        self.addCleanup(log_file.close)
        proc = subprocess.Popen(
            [sys.executable, str(SCRIPTS / "run_committee_signing.py"), "--members", str(d / "members.json"),
             "--parties", "4", "--service-dir", str(svc), "--chain-id", TOWER_CHAIN, "--epoch", str(epoch),
             "--finality", "dytallix", "--seats-height", str(seats_height),
             "--service-idle-timeout", "7200", "--report", str(d / f"report-{epoch}.json")],
            stdout=log_file, stderr=subprocess.STDOUT, start_new_session=True)
        self.addCleanup(lambda: proc.poll() is None and os.killpg(proc.pid, 9))
        return proc

    def wait(self, proc, path, log, deadline):
        while not path.exists():
            self.assertIsNone(proc.poll(), log.read_text()[-2000:])
            self.assertLess(time.time(), deadline, f"timed out waiting for {path}")
            time.sleep(2)

    def test_outgoing_members_sign_and_submit_the_rotation_to_the_incoming_key(self):
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False, "epoch_length": 7,
                 "key_id_hex": "", "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 1, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        # P2-R66: A's seats at height 7 (index 1, the genesis key's epoch on a keyless chain), B's
        # at 14 (index 2): one key per index (Rule admit), the rotation names B's index (Rule rot)
        addresses = ["%040X" % (0xA0 + i) for i in range(4)]
        validators = {"jsonrpc": "2.0", "id": -1, "result": {"block_height": "7", "count": "4", "total": "4",
                      "validators": [{"address": a, "pub_key": {"type": "cometbft/PubKeyMlDsa65", "value": ""},
                                      "voting_power": "1", "proposer_priority": "0"} for a in addresses]}}
        node = DN.DevNode(TOWER_CHAIN, latest=100, tower=tower, keys=keys, validators={7: validators, 14: {**validators, "result": {**validators["result"], "block_height": "14"}}})
        self.addCleanup(node.close)
        with tempfile.TemporaryDirectory() as tmp:
            d, port = pathlib.Path(tmp) / "m", 20000 + secrets.randbelow(80) * 100
            subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers", "1,1,1,1",
                            "--seats", "4", "--mpspdz", MPSPDZ_DIR, "--ports", f"{port}-{port + 4000}",
                            "--finality", "dytallix", "--chain-id", TOWER_CHAIN, "--rpc", node.url,
                            "--epoch-length", "7", "--validator-addresses", ",".join(addresses)],
                           check=True, capture_output=True)
            deadline = time.time() + 3 * 3600
            svc_a, svc_b = d / "svc-a", d / "svc-b"
            log_a, log_b = d / "a.log", d / "b.log"
            t0 = time.time()
            a = self.start(d, svc_a, 0, log_a)
            self.wait(a, svc_a / "public_key.hex", log_a, deadline)
            b = self.start(d, svc_b, 1, log_b, seats_height=14)  # after A's keygen: a member runs one command at a time
            self.wait(b, svc_b / "public_key.hex", log_b, deadline)
            t_keys = time.time()
            pk_a = bytes.fromhex((svc_a / "public_key.hex").read_text().strip())
            pk_b = bytes.fromhex((svc_b / "public_key.hex").read_text().strip())
            self.assertNotEqual(pk_a, pk_b)
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk_a).hexdigest()
            subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "submit", str(d), str(svc_a),
                            "000-rotation", "rotation", "--effective-epoch", "2", "--incoming-epoch", "1",
                            "--new-key-from", str(svc_b)], check=True, capture_output=True)
            self.wait(a, svc_a / "out" / "000-rotation.json", log_a, deadline)
            (svc_a / "stop").write_text("")  # P2-R48: the rotation does not end A's epoch
            a.wait(timeout=600)
            (svc_b / "stop").write_text("")
            b.wait(timeout=600)
            entry = json.loads((svc_a / "out" / "000-rotation.json").read_text())
            report = json.loads((d / "report-0.json").read_text())
            print(f"\nlive rotation: keygens {t_keys - t0:.0f} s, rotation {entry.get('seconds')} s, "
                  f"attempts {entry.get('attempts')}", file=sys.stderr)
            self.assertTrue(entry["accepted"], entry)
            self.assertTrue(entry["members_signatures_agree"])
            self.assertEqual([o["outcome"] for o in entry["submitted"]], ["admitted"] * 4)
            self.assertEqual(report["ended_by"], "stop")
            self.assertEqual(len(node.txs), 4)
            self.assertEqual(len(set(node.txs)), 1)  # every member sent the same bytes
            tx = json.loads(bytes.fromhex(node.txs[0][2:]))
            self.assertEqual(tx["type"], "committee_rotation")
            rot = base64.b64decode(tx["envelope_base64"])
            self.assertEqual(len(rot), 5302)
            self.assertEqual(int.from_bytes(rot[1:9], "big"), 2)
            self.assertEqual(rot[9:1961], pk_b)
            self.assertEqual(rot[1961:1993], hashlib.sha3_256(pk_a).digest())
            message = bytes.fromhex(rotation_cli_message(TOWER_CHAIN, 2, pk_b.hex()))
            self.assertTrue(R.verify(pk_a, message, rot[1993:]))
            out = subprocess.run([str(CLI), "dytallix-assemble-rotation", "--chain-id", TOWER_CHAIN,
                                  "--effective-epoch", "2", "--new-key", pk_b.hex(), "--signer-key", pk_a.hex(),
                                  "--signature", rot[1993:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(json.loads(out.stdout)["encoded_hex"], rot.hex())


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveHandoverJoinTest(unittest.TestCase):
    """Plan 2 Task 7 step 6, live (real MP-SPDZ, dev node): a validator joins. Committee A (3
    validators, n = 3) is keyed from the set at height 7; the set at 14 adds a fourth. At
    boundary e = 2 the handover driver runs B's keygen (n = 4, seats at 14), collects 3 of 4
    incoming roster-key authorisations, and A's members (rotation_key_source incoming-quorum)
    check them on their own node, sign committee-rotation/v1 with effective_epoch 2 (P2-R68)
    and submit it; the node shows it pending; checked offline. Checkpoints at these synthetic
    heights are out of scope (there are no real blocks): the stub head (100) is past epoch 2's
    window, so the driver records it as skipped and never calls the checkpoint stub."""

    ADDRESSES = ["%040X" % (0xA0 + i) for i in range(4)]

    def validators(self, count, height):
        return {"jsonrpc": "2.0", "id": -1, "result": {
            "block_height": str(height), "count": str(count), "total": str(count),
            "validators": [{"address": a, "pub_key": {"type": "cometbft/PubKeyMlDsa65", "value": ""},
                            "voting_power": "1", "proposer_priority": "0"} for a in self.ADDRESSES[:count]]}}

    def service(self, d, svc, epoch, parties, seats_height, log):
        log_file = log.open("w")
        self.addCleanup(log_file.close)
        proc = subprocess.Popen(
            [sys.executable, str(SCRIPTS / "run_committee_signing.py"), "--members", str(d / "members.json"),
             "--parties", str(parties), "--service-dir", str(svc), "--chain-id", TOWER_CHAIN, "--epoch", str(epoch),
             "--finality", "dytallix", "--seats-height", str(seats_height), "--service-idle-timeout", "7200",
             "--report", str(svc.parent / f"report-{epoch}.json")],
            stdout=log_file, stderr=subprocess.STDOUT, start_new_session=True)
        self.addCleanup(lambda: proc.poll() is None and os.killpg(proc.pid, 9))
        return proc

    def wait(self, proc, path, log, deadline):
        while not path.exists():
            self.assertIsNone(proc.poll(), log.read_text()[-2000:])
            self.assertLess(time.time(), deadline, f"timed out waiting for {path}")
            time.sleep(2)

    def test_a_joining_validator_is_handed_over_to(self):
        import handover_driver as HD
        import session as SESSION
        # nothing certified before A's key exists (genesis, Rule admit); epoch 1 once it does
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False, "epoch_length": 7,
                 "key_id_hex": "", "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 1, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}

        class Node(DN.DevNode):
            def record(self, tx):  # DEVELOPMENT ONLY chain: an admitted rotation becomes pending
                body = json.loads(bytes.fromhex(tx[2:] if tx.startswith("0x") else tx))
                if body.get("type") == "committee_rotation":
                    rot = base64.b64decode(body["envelope_base64"])
                    keys["pending"] = {"key_id_hex": hashlib.sha3_256(rot[9:1961]).hexdigest(),
                                       "effective_epoch": int.from_bytes(rot[1:9], "big")}

        node = Node(TOWER_CHAIN, latest=100, tower=tower, keys=keys,
                    validators={7: self.validators(3, 7), 14: self.validators(4, 14)})
        self.addCleanup(node.close)
        with tempfile.TemporaryDirectory() as tmp:
            root, port = pathlib.Path(tmp), 20000 + secrets.randbelow(40) * 100
            a, b = root / "a", root / "b"
            common = ["--seats", "4", "--mpspdz", MPSPDZ_DIR, "--finality", "dytallix", "--chain-id", TOWER_CHAIN,
                      "--rpc", node.url, "--epoch-length", "7"]
            for d, count, ports, extra in ((b, 4, f"{port + 2000}-{port + 4000}", []),
                                           (a, 3, f"{port}-{port + 2000}",
                                            ["--rotation-key-source", "incoming-quorum", "--roster-from", str(b)])):
                p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers",
                                    ",".join(["1"] * count), "--ports", ports, *common,
                                    "--validator-addresses", ",".join(self.ADDRESSES[:count]), *extra],
                                   capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stderr)
            deadline = time.time() + 3 * 3600
            svc_a, svc_b, log_a, log_b = root / "svc-a", root / "svc-b", root / "a.log", root / "b.log"
            t0 = time.time()
            proc_a = self.service(a, svc_a, 0, 3, 7, log_a)
            self.wait(proc_a, svc_a / "public_key.hex", log_a, deadline)
            pk_a = bytes.fromhex((svc_a / "public_key.hex").read_text().strip())
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk_a).hexdigest()
            tower.update(certified_height=7, last_certified_epoch=1)
            started = {}

            class Ops:
                def checkpoint(ops, epoch, committee, deadline_):
                    started.setdefault("checkpoints", []).append((epoch, committee))
                    return True  # out of scope (no real blocks at these heights): recorded as landed

                def keygen(ops, height):
                    started["b"] = self.service(b, svc_b, 1, 4, height, log_b)
                    self.wait(started["b"], svc_b / "public_key.hex", log_b, deadline)
                    return bytes.fromhex((svc_b / "public_key.hex").read_text().strip())

                def authorise(ops, effective, new_key, height):  # DEVELOPMENT ONLY: the harness holds every roster key
                    message = SESSION.incoming_authorisation(TOWER_CHAIN, effective, new_key)
                    return [{"validator_address": self.ADDRESSES[i], "signature": SESSION.sign_statement(
                        SESSION.load_roster_key(b / f"roster-key-{i}"), message)} for i in (1, 2, 3)]

                def rotate(ops, effective, new_key, height, auths):
                    (svc_a / "inbox" / "000-rotation.json").write_text(json.dumps(
                        {"type": "rotation", "effective_epoch": effective, "new_public_key": new_key.hex(),
                         "seats_height": height, "incoming_authorisations": auths}))
                    self.wait(proc_a, svc_a / "out" / "000-rotation.json", log_a, deadline)

            member = M.Member(a / "member-0.json")
            driver = HD.HandoverDriver(HD.NodeChain(member), Ops(), epoch_length=7,
                                       committee_seats=member.seats_at(7)["seats"],
                                       committee=keys["current_key_id_hex"], checkpoint_deadline_s=600,
                                       rotation_deadline_s=600, poll_s=2)
            report = driver.on_boundary(2)
            pk_b = bytes.fromhex((svc_b / "public_key.hex").read_text().strip())
            for svc, proc in ((svc_a, proc_a), (svc_b, started["b"])):
                (svc / "stop").write_text("")
                proc.wait(timeout=600)
            print(f"\nlive handover (join): {time.time() - t0:.0f} s; report {report}", file=sys.stderr)
            self.assertEqual(report["action"], "handover", report)
            self.assertEqual(driver.committee_seats, [[x, 1] for x in self.ADDRESSES])
            self.assertEqual(driver.committee, hashlib.sha3_256(pk_b).hexdigest())
            # the stub head (100) is past epoch 2's window (h + E = 21): since e469481 the driver
            # records epoch 2 as skipped without calling the checkpoint op (no data is read)
            self.assertNotIn("checkpoints", started)
            self.assertEqual(driver.skipped, [2])
            self.assertEqual(driver.next_epoch, 3)
            entry = json.loads((svc_a / "out" / "000-rotation.json").read_text())
            self.assertTrue(entry["accepted"] and entry["members_signatures_agree"], entry)
            self.assertEqual(len(node.txs), 3)  # every A member submits
            self.assertEqual(len(set(node.txs)), 1)
            rot = base64.b64decode(json.loads(bytes.fromhex(node.txs[0][2:]))["envelope_base64"])
            self.assertEqual((len(rot), int.from_bytes(rot[1:9], "big"), rot[9:1961]), (5302, 2, pk_b))
            self.assertEqual(rot[1961:1993], hashlib.sha3_256(pk_a).digest())
            out = subprocess.run([str(CLI), "dytallix-assemble-rotation", "--chain-id", TOWER_CHAIN,
                                  "--effective-epoch", "2", "--new-key", pk_b.hex(), "--signer-key", pk_a.hex(),
                                  "--signature", rot[1993:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(json.loads(out.stdout)["encoded_hex"], rot.hex())
            self.assertEqual(keys["pending"], {"key_id_hex": hashlib.sha3_256(pk_b).hexdigest(), "effective_epoch": 2})


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveRelayFreeHandoverTest(unittest.TestCase):
    """The coordinator-free analogue of LiveHandoverJoinTest, in the daemon path: committee A
    (3 validators, n = 3, keyed through the setup relay as before) hands over to B (the set at
    2E adds a fourth validator, n = 4) with no relay and no scheduler. Four daemons
    (tower_certifier.build_daemon, one per validator, in threads; validator 3 is a joiner with
    no A member) each run driver.on_boundary(2): B's members enroll at 2E, exchange roster-signed
    enroll replies through the board, build the manifest and run coin and keygen at chain
    windows; each signs its own authorisation; A's members collect a quorum from the board, sign
    committee-rotation/v1 (effective_epoch 2) at epoch 2's windows and submit it; the node shows
    it pending. The node's height advances one block per second. Checkpoints at these synthetic
    heights are out of scope, as in LiveHandoverJoinTest: the driver's checkpoint is a stub."""

    ADDRESSES = LiveHandoverJoinTest.ADDRESSES
    E = 100_000  # blocks per tower epoch: long enough that epoch 2 never passes during the run
    # windows in blocks (= seconds here). Setup runs at the window after the latest ready item
    # (P2-R85), so its window need not outlast the four serial compiles; the start slack is the
    # deployed one (dry run repin: 6 blocks). The signing window keeps the deployed invariant
    # phase_timeout + margin < B (a member that misses a start slack must not make the others
    # wait past the next window: the first departure run broke it, 600 s in 240 s windows)
    SETUP_BLOCKS, SIGN_BLOCKS, SLACK, PHASE_TIMEOUT = 120, 360, 6, 300

    def validators(self, count, height):
        return LiveHandoverJoinTest.validators(self, count, height)

    def test_a_joining_validator_is_handed_over_to_without_a_relay(self):
        import threading
        import members as MS
        import tower_certifier as TC
        E = self.E
        # nothing certified before A's key exists (genesis, Rule admit); epoch 1 once it does
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False, "epoch_length": E,
                 "key_id_hex": "", "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 1, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        clock = {"start": None}

        class Node(DN.DevNode):
            @property
            def latest(self):  # 2E + 2 until the daemons start, then one block per second
                return 2 * E + 2 + (0 if clock["start"] is None else int(time.time() - clock["start"]))

            @latest.setter
            def latest(self, value):
                pass

            def record(self, tx):  # DEVELOPMENT ONLY chain: an admitted rotation becomes pending
                body = json.loads(bytes.fromhex(tx[2:] if tx.startswith("0x") else tx))
                if body.get("type") == "committee_rotation":
                    rot = base64.b64decode(body["envelope_base64"])
                    keys["pending"] = {"key_id_hex": hashlib.sha3_256(rot[9:1961]).hexdigest(),
                                       "effective_epoch": int.from_bytes(rot[1:9], "big")}

        node = Node(TOWER_CHAIN, tower=tower, keys=keys,
                    validators={E: self.validators(3, E), 2 * E: self.validators(4, 2 * E)})
        self.addCleanup(node.close)
        with tempfile.TemporaryDirectory() as tmp:
            root, port = pathlib.Path(tmp), 20000 + secrets.randbelow(40) * 100
            a, b = root / "a", root / "b"
            common = ["--seats", "4", "--mpspdz", MPSPDZ_DIR, "--finality", "dytallix", "--chain-id", TOWER_CHAIN,
                      "--rpc", node.url, "--epoch-length", str(E), "--max-attempts", "64",
                      "--attempt-start-slack", str(self.SLACK), "--phase-timeout", str(self.PHASE_TIMEOUT)]
            for d, count, ports, extra in (
                    (b, 4, f"{port + 2000}-{port + 4000}", ["--attempt-blocks", str(self.SETUP_BLOCKS)]),
                    (a, 3, f"{port}-{port + 2000}", ["--attempt-blocks", str(self.SIGN_BLOCKS),
                                                     "--rotation-key-source", "incoming-quorum",
                                                     "--roster-from", str(b)])):
                p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers",
                                    ",".join(["1"] * count), "--ports", ports, *common,
                                    "--validator-addresses", ",".join(self.ADDRESSES[:count]), *extra],
                                   capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stderr)
            for i in range(4):  # a keygen run's own bound (no start slack in setup: P2-R85)
                cfg = json.loads((b / f"member-{i}.json").read_text())
                cfg.update(setup_timeout_s=1800)
                (b / f"member-{i}.json").write_text(json.dumps(cfg, indent=1))
            t0 = time.time()
            relay = MS.MemberCommittee(a / "members.json", 3, 0, port, port + 2000, phase_timeout=1800,
                                       seats_height=E)
            key_a, _ = relay.dealerless_keygen()  # setup of A: the relay carries roster-signed statements only
            pk_a = key_a["public_key"]
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk_a).hexdigest()
            tower.update(certified_height=E, last_certified_epoch=1)
            t_keyed = time.time()
            board, lock = TC.FileBoard(root / "board"), threading.Lock()  # lock: one compile at a time (16 GB)
            reports, drivers, checkpoints, errors = [None] * 4, [None] * 4, [], []

            def validator(i):
                try:
                    out = M.Member(a / f"member-{i}.json") if i < 3 else None
                    daemon = TC.build_daemon(out, 0 if out else None, root / f"metrics-{i}.jsonl", retry_s=5,
                                             poll_s=2, rotation_deadline_s=3600, incoming_epoch=1,
                                             incoming=M.Member(b / f"member-{i}.json"), board=board,
                                             prepare_lock=lock, deadline_blocks=3600)
                    daemon.driver.ops.checkpoint = lambda epoch, committee, deadline=None: \
                        checkpoints.append((i, epoch, committee)) or True
                    drivers[i] = daemon.driver
                    reports[i] = daemon.driver.on_boundary(2)
                except Exception as e:  # noqa: BLE001 - reported below
                    errors.append(f"validator {i}: {type(e).__name__}: {e}")

            clock["start"] = time.time()
            threads = [threading.Thread(target=validator, args=(i,)) for i in range(4)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            print(f"\nlive relay-free handover (join): {time.time() - t0:.0f} s total, "
                  f"{time.time() - t_keyed:.0f} s after A's keygen; reports {reports}", file=sys.stderr)
            self.assertEqual(errors, [])
            pk_b = M.Member(b / "member-3.json").key(M.Member(b / "member-3.json").load(1))["public_key"]
            for i in range(4):
                self.assertEqual(reports[i]["action"], "handover", reports[i])
                self.assertEqual(drivers[i].committee, hashlib.sha3_256(pk_b).hexdigest())
                self.assertEqual(drivers[i].committee_seats, [[x, 1] for x in self.ADDRESSES])
            self.assertEqual(sorted(checkpoints), [(i, 2, hashlib.sha3_256(pk_b).hexdigest()) for i in range(4)])
            items = board.get(TC.handover_topic(TOWER_CHAIN, 2))
            self.assertEqual(sorted(n for n in items if n.startswith(("enroll-", "auth-"))),
                             sorted([f"auth-{x}" for x in self.ADDRESSES] + [f"enroll-{i}" for i in range(4)]))
            for phase in ("coin", "keygen"):  # every seat holder's ready item (P2-R85)
                self.assertTrue(all(f"ready-{phase}-0-{x}" in items for x in self.ADDRESSES), sorted(items))
            self.assertEqual(len(node.txs), 3)  # every A member submits through its own node
            self.assertEqual(len(set(node.txs)), 1)
            rot = base64.b64decode(json.loads(bytes.fromhex(node.txs[0][2:]))["envelope_base64"])
            self.assertEqual((len(rot), int.from_bytes(rot[1:9], "big"), rot[9:1961]), (5302, 2, pk_b))
            self.assertEqual(rot[1961:1993], hashlib.sha3_256(pk_a).digest())
            out = subprocess.run([str(CLI), "dytallix-assemble-rotation", "--chain-id", TOWER_CHAIN,
                                  "--effective-epoch", "2", "--new-key", pk_b.hex(), "--signer-key", pk_a.hex(),
                                  "--signature", rot[1993:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(json.loads(out.stdout)["encoded_hex"], rot.hex())
            self.assertEqual(keys["pending"], {"key_id_hex": hashlib.sha3_256(pk_b).hexdigest(), "effective_epoch": 2})


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveRelayFreeDaemonCliTest(unittest.TestCase):
    """LiveRelayFreeHandoverTest's join, through the real daemon command: four tower_certifier.py
    processes (three with --config and --incoming-config, the joiner with --incoming-config only),
    no shared directory: each serves its own board items (--board-serve) and reads the others'
    (--board-peers, PeerBoard); compiles take turns through --prepare-lock. Passes once the node
    shows B's key pending with all three A members' identical rotations; the daemons are then
    stopped (checkpoints at these synthetic heights cannot land, as in the other live tests)."""

    ADDRESSES = LiveHandoverJoinTest.ADDRESSES
    E = LiveRelayFreeHandoverTest.E
    SETUP_BLOCKS, SIGN_BLOCKS = LiveRelayFreeHandoverTest.SETUP_BLOCKS, LiveRelayFreeHandoverTest.SIGN_BLOCKS
    SLACK, PHASE_TIMEOUT = LiveRelayFreeHandoverTest.SLACK, LiveRelayFreeHandoverTest.PHASE_TIMEOUT

    def validators(self, count, height):
        return LiveHandoverJoinTest.validators(self, count, height)

    def test_four_daemon_processes_hand_over_over_peer_boards(self):
        self.handover()

    def test_a_daemon_killed_during_its_coin_round_rejoins_after_a_restart(self):
        """Validator 2's daemon is killed (process group, MP-SPDZ parties included) once its
        coin round 0 is posted, then started again: it reposts its enroll reply, compiles again
        (cached) and posts round 1; the others' round 0 fails at the setup timeout and they move
        to round 1, where all four meet (P2-R85)."""
        self.handover(restart=2)

    def handover(self, restart=None):
        import members as MS
        E = self.E
        # nothing certified before A's key exists (genesis, Rule admit); epoch 1 once it does
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False, "epoch_length": E,
                 "key_id_hex": "", "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 1, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        clock = {"start": None}

        class Node(DN.DevNode):
            @property
            def latest(self):
                return 2 * E + 2 + (0 if clock["start"] is None else int(time.time() - clock["start"]))

            @latest.setter
            def latest(self, value):
                pass

            def record(self, tx):  # DEVELOPMENT ONLY chain: an admitted rotation becomes pending
                body = json.loads(bytes.fromhex(tx[2:] if tx.startswith("0x") else tx))
                if body.get("type") == "committee_rotation":
                    rot = base64.b64decode(body["envelope_base64"])
                    keys["pending"] = {"key_id_hex": hashlib.sha3_256(rot[9:1961]).hexdigest(),
                                       "effective_epoch": int.from_bytes(rot[1:9], "big")}

        node = Node(TOWER_CHAIN, tower=tower, keys=keys,
                    validators={E: self.validators(3, E), 2 * E: self.validators(4, 2 * E)})
        self.addCleanup(node.close)
        with tempfile.TemporaryDirectory() as tmp:
            root, port = pathlib.Path(tmp), 20000 + secrets.randbelow(40) * 100
            board_port = 29000 + secrets.randbelow(200) * 4
            a, b = root / "a", root / "b"
            common = ["--seats", "4", "--mpspdz", MPSPDZ_DIR, "--finality", "dytallix", "--chain-id", TOWER_CHAIN,
                      "--rpc", node.url, "--epoch-length", str(E), "--max-attempts", "64",
                      "--attempt-start-slack", str(self.SLACK), "--phase-timeout", str(self.PHASE_TIMEOUT)]
            for d, count, ports, extra in (
                    (b, 4, f"{port + 2000}-{port + 4000}", ["--attempt-blocks", str(self.SETUP_BLOCKS)]),
                    (a, 3, f"{port}-{port + 2000}", ["--attempt-blocks", str(self.SIGN_BLOCKS),
                                                     "--rotation-key-source", "incoming-quorum",
                                                     "--roster-from", str(b)])):
                p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers",
                                    ",".join(["1"] * count), "--ports", ports, *common,
                                    "--validator-addresses", ",".join(self.ADDRESSES[:count]), *extra],
                                   capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stderr)
            for i in range(4):
                cfg = json.loads((b / f"member-{i}.json").read_text())
                # with a restart, the others' abandoned round fails at this bound (a keygen run at
                # n = 4 on the Mac takes well under it)
                cfg.update(setup_timeout_s=1800 if restart is None else 600)
                (b / f"member-{i}.json").write_text(json.dumps(cfg, indent=1))
            t0 = time.time()
            relay = MS.MemberCommittee(a / "members.json", 3, 0, port, port + 2000, phase_timeout=1800,
                                       seats_height=E)
            key_a, _ = relay.dealerless_keygen()  # setup of A: the relay carries roster-signed statements only
            pk_a = key_a["public_key"]
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk_a).hexdigest()
            tower.update(certified_height=E, last_certified_epoch=1)
            t_keyed = time.time()
            urls = [f"http://127.0.0.1:{board_port + i}" for i in range(4)]
            procs, logs = [None] * 4, [None] * 4
            clock["start"] = time.time()

            def start(i, run=0):
                argv = [sys.executable, "-B", str(SCRIPTS / "tower_certifier.py"),
                        "--incoming-config", str(b / f"member-{i}.json"), "--incoming-epoch", "1",
                        "--board", str(root / f"board-{i}"), "--board-serve", f"127.0.0.1:{board_port + i}",
                        "--board-peers", ",".join(u for j, u in enumerate(urls) if j != i),
                        "--prepare-lock", str(root / "prepare.lock"), "--metrics", str(root / f"metrics-{i}.jsonl"),
                        "--retry-s", "5", "--poll-s", "2", "--last-epoch", "2",
                        # the first CLI run: A's rotation took > 1 h (8 rejections in a row) and
                        # the joiner paused at the default 3,600 s, then exited at --last-epoch
                        "--rotation-deadline-s", "14400"]
                if i < 3:
                    argv += ["--config", str(a / f"member-{i}.json"), "--mpc-epoch", "0"]
                log = root / f"daemon-{i}-{run}.log"
                fh = log.open("w")
                self.addCleanup(fh.close)
                proc = subprocess.Popen(argv, stdout=fh, stderr=subprocess.STDOUT, start_new_session=True)
                self.addCleanup(lambda p=proc: p.poll() is None and os.killpg(p.pid, 9))
                procs[i], logs[i] = proc, log

            for i in range(4):
                start(i)
            topic = pathlib.PurePath(TOWER_CHAIN, "handover-2")
            restarted_at = None
            deadline = time.time() + 3 * 3600
            while not (keys["pending"] and len(node.txs) >= 3):
                if restart is not None and restarted_at is None and \
                        (root / f"board-{restart}" / topic / f"ready-coin-0-{self.ADDRESSES[restart]}.json").exists():
                    time.sleep(20)  # its coin run under way (or about to be): kill it mid-setup
                    os.killpg(procs[restart].pid, 9)
                    procs[restart].wait()
                    restarted_at = time.time()
                    start(restart, run=1)
                for i, proc in enumerate(procs):
                    self.assertIsNone(proc.poll(), f"daemon {i} exited: {logs[i].read_text()[-3000:]}")
                self.assertLess(time.time(), deadline, "no rotation pending within 3 h")
                time.sleep(5)
            if restart is not None:
                self.assertIsNotNone(restarted_at, "the daemon to restart never posted its coin round 0")
                for i in range(4):  # every member met again in round 1
                    item = root / f"board-{i}" / topic / f"ready-coin-1-{self.ADDRESSES[i]}.json"
                    self.assertTrue(item.exists(), i)
                m = M.Member(b / f"member-{restart}.json")
                self.assertEqual(m.load(1)["stage"], "keyed")
            time.sleep(10)  # let every A member's submission arrive
            for proc in procs:
                if proc.poll() is None:
                    os.killpg(proc.pid, 9)
            print(f"\nlive relay-free daemons (CLI, PeerBoard): {time.time() - t0:.0f} s total, "
                  f"{time.time() - t_keyed:.0f} s after A's keygen", file=sys.stderr)
            pk_b = M.Member(b / "member-3.json").key(M.Member(b / "member-3.json").load(1))["public_key"]
            for i in range(4):  # every B member keyed alike, through its own process
                m = M.Member(b / f"member-{i}.json")
                self.assertEqual(m.key(m.load(1))["public_key"], pk_b, i)
                own = {f.name for f in (root / f"board-{i}" / TOWER_CHAIN / "handover-2").glob("*.json")}
                self.assertIn(f"enroll-{i}.json", own)  # each daemon holds only its own items
                self.assertFalse(any(n.startswith(f"enroll-{j}.") for j in range(4) if j != i for n in own))
            self.assertEqual(len(node.txs), 3)
            self.assertEqual(len(set(node.txs)), 1)
            rot = base64.b64decode(json.loads(bytes.fromhex(node.txs[0][2:]))["envelope_base64"])
            self.assertEqual((len(rot), int.from_bytes(rot[1:9], "big"), rot[9:1961]), (5302, 2, pk_b))
            out = subprocess.run([str(CLI), "dytallix-assemble-rotation", "--chain-id", TOWER_CHAIN,
                                  "--effective-epoch", "2", "--new-key", pk_b.hex(), "--signer-key", pk_a.hex(),
                                  "--signature", rot[1993:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(keys["pending"], {"key_id_hex": hashlib.sha3_256(pk_b).hexdigest(), "effective_epoch": 2})


@unittest.skipUnless(MPSPDZ_DIR and CLI.exists(), "set LATAGG_MPSPDZ to an MP-SPDZ build; needs the CLI")
class LiveRelayFreeDepartureTest(unittest.TestCase):
    """Relay-free gap 5, live: a validator departs. Committee A (4 validators, n = 4, keyed
    through the setup relay) hands over to B (the set at 2E drops validator 3, n = 3) with no
    relay: validators 0-2 run both roles; validator 3 has only its A member, learns the new key
    from a board quorum of B's authorisations and signs the rotation with the other A members.
    Then: every daemon restarted after the handover serves B (no second keygen or rotation),
    and once the node shows B's key in force each A member, departing or staying, scrubs its
    old shares (P2-R63). Same chain clock and settings as LiveRelayFreeHandoverTest."""

    ADDRESSES = LiveHandoverJoinTest.ADDRESSES
    E = LiveRelayFreeHandoverTest.E
    SETUP_BLOCKS, SIGN_BLOCKS = LiveRelayFreeHandoverTest.SETUP_BLOCKS, LiveRelayFreeHandoverTest.SIGN_BLOCKS
    SLACK, PHASE_TIMEOUT = LiveRelayFreeHandoverTest.SLACK, LiveRelayFreeHandoverTest.PHASE_TIMEOUT

    def validators(self, count, height):
        return LiveHandoverJoinTest.validators(self, count, height)

    def test_a_departing_validator_hands_over_without_a_relay(self):
        import threading
        import members as MS
        import tower_certifier as TC
        E = self.E
        # nothing certified before A's key exists (genesis, Rule admit); epoch 1 once it does
        tower = {"certified_height": 0, "last_certified_epoch": None, "frozen": False, "epoch_length": E,
                 "key_id_hex": "", "evidence_horizon_blocks": None, "evidence_horizon_seconds": None}
        keys = {"current_key_id_hex": "", "current_effective_epoch": 1, "floor_epoch": 0,
                "pending": None, "max_key_age_epochs": 4}
        clock = {"start": None}

        class Node(DN.DevNode):
            @property
            def latest(self):
                return 2 * E + 2 + (0 if clock["start"] is None else int(time.time() - clock["start"]))

            @latest.setter
            def latest(self, value):
                pass

            def record(self, tx):  # DEVELOPMENT ONLY chain: an admitted rotation becomes pending
                body = json.loads(bytes.fromhex(tx[2:] if tx.startswith("0x") else tx))
                if body.get("type") == "committee_rotation":
                    rot = base64.b64decode(body["envelope_base64"])
                    keys["pending"] = {"key_id_hex": hashlib.sha3_256(rot[9:1961]).hexdigest(),
                                       "effective_epoch": int.from_bytes(rot[1:9], "big")}

        node = Node(TOWER_CHAIN, tower=tower, keys=keys,
                    validators={E: self.validators(4, E), 2 * E: self.validators(3, 2 * E)})
        self.addCleanup(node.close)
        with tempfile.TemporaryDirectory() as tmp:
            root, port = pathlib.Path(tmp), 20000 + secrets.randbelow(40) * 100
            a, b = root / "a", root / "b"
            common = ["--seats", "4", "--mpspdz", MPSPDZ_DIR, "--finality", "dytallix", "--chain-id", TOWER_CHAIN,
                      "--rpc", node.url, "--epoch-length", str(E), "--max-attempts", "64",
                      "--attempt-start-slack", str(self.SLACK), "--phase-timeout", str(self.PHASE_TIMEOUT)]
            for d, count, ports, extra in (  # A first: B reuses A's roster (it pins the leaver too)
                    (a, 4, f"{port}-{port + 2000}", ["--attempt-blocks", str(self.SIGN_BLOCKS),
                                                     "--rotation-key-source", "incoming-quorum"]),
                    (b, 3, f"{port + 2000}-{port + 4000}", ["--attempt-blocks", str(self.SETUP_BLOCKS),
                                                            "--roster-from", str(a)])):
                p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(d), "--powers",
                                    ",".join(["1"] * count), "--ports", ports, *common,
                                    "--validator-addresses", ",".join(self.ADDRESSES[:count]), *extra],
                                   capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stderr)
            for i in range(3):
                cfg = json.loads((b / f"member-{i}.json").read_text())
                cfg.update(setup_timeout_s=1800)
                (b / f"member-{i}.json").write_text(json.dumps(cfg, indent=1))
            t0 = time.time()
            relay = MS.MemberCommittee(a / "members.json", 4, 0, port, port + 2000, phase_timeout=1800,
                                       seats_height=E)
            key_a, _ = relay.dealerless_keygen()  # setup of A: the relay carries roster-signed statements only
            pk_a = key_a["public_key"]
            tower["key_id_hex"] = keys["current_key_id_hex"] = hashlib.sha3_256(pk_a).hexdigest()
            tower.update(certified_height=E, last_certified_epoch=1)
            t_keyed = time.time()
            board, lock = TC.FileBoard(root / "board"), threading.Lock()
            reports, drivers, errors = [None] * 4, [None] * 4, []

            def build(i):
                daemon = TC.build_daemon(M.Member(a / f"member-{i}.json"), 0, root / f"metrics-{i}.jsonl",
                                         retry_s=5, poll_s=2, rotation_deadline_s=3600, incoming_epoch=1,
                                         incoming=M.Member(b / f"member-{i}.json") if i < 3 else None,
                                         board=board, prepare_lock=lock, deadline_blocks=3600)
                daemon.driver.ops.checkpoint = lambda epoch, committee, deadline=None: True  # out of scope
                return daemon

            def validator(i):
                try:
                    daemon = build(i)
                    drivers[i] = daemon.driver
                    reports[i] = daemon.driver.on_boundary(2)
                except Exception as e:  # noqa: BLE001 - reported below
                    errors.append(f"validator {i}: {type(e).__name__}: {e}")

            clock["start"] = time.time()
            threads = [threading.Thread(target=validator, args=(i,)) for i in range(4)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            print(f"\nlive relay-free handover (departure): {time.time() - t0:.0f} s total, "
                  f"{time.time() - t_keyed:.0f} s after A's keygen; reports {reports}", file=sys.stderr)
            self.assertEqual(errors, [])
            pk_b = M.Member(b / "member-0.json").key(M.Member(b / "member-0.json").load(1))["public_key"]
            id_b = hashlib.sha3_256(pk_b).hexdigest()
            for i in range(4):
                self.assertEqual(reports[i]["action"], "handover", reports[i])
                self.assertEqual(drivers[i].committee, id_b)  # the leaver too: it now only watches
                self.assertEqual(drivers[i].committee_seats, [[x, 1] for x in self.ADDRESSES[:3]])
            self.assertEqual(len(node.txs), 4)  # every A member, the leaver included, submits
            self.assertEqual(len(set(node.txs)), 1)
            rot = base64.b64decode(json.loads(bytes.fromhex(node.txs[0][2:]))["envelope_base64"])
            self.assertEqual((len(rot), int.from_bytes(rot[1:9], "big"), rot[9:1961]), (5302, 2, pk_b))
            out = subprocess.run([str(CLI), "dytallix-assemble-rotation", "--chain-id", TOWER_CHAIN,
                                  "--effective-epoch", "2", "--new-key", pk_b.hex(), "--signer-key", pk_a.hex(),
                                  "--signature", rot[1993:].hex()], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout)
            self.assertEqual(keys["pending"], {"key_id_hex": id_b, "effective_epoch": 2})
            # restart after the handover: every daemon serves B, nothing keys or signs again
            keys.update(current_key_id_hex=id_b, current_effective_epoch=2, pending=None)
            tower["key_id_hex"] = id_b
            restarted = [build(i) for i in range(4)]
            for i, daemon in enumerate(restarted):
                self.assertEqual((daemon.driver.committee, daemon.driver.new_key), (id_b, None), i)
                self.assertEqual(daemon.serving()[1], 1 if i < 3 else 0)
            # the new key in force: every A member scrubs its old shares, the leaver included
            for i, daemon in enumerate(restarted):
                self.assertTrue(daemon.retire(), i)
                self.assertEqual(M.Member(a / f"member-{i}.json").load(0)["stage"], "scrubbed")
            print(f"live relay-free departure: restart + scrub checked, {time.time() - t0:.0f} s", file=sys.stderr)


class MemberCommitteeDytallixTest(unittest.TestCase):
    """The real MemberCommittee under dytallix finality, over stub transports: it compares the
    members' own messages (no reference), and keeps every member's submit outcome."""

    def committee(self, behave):
        import members as MS

        class Transport:
            def __init__(self, i):
                self.i = i

            def call(self, command, req, timeout=None):
                return behave(self.i, command, req)

            def __str__(self):
                return f"member{self.i}"

        c = MS.MemberCommittee.__new__(MS.MemberCommittee)
        c.members, c.epoch, c.phase_timeout, c.parties = [Transport(i) for i in range(3)], 0, 60, 5
        return MS, c

    def test_check_without_a_reference_compares_members_with_each_other(self):
        msgs = ["aa", "aa", "bb"]
        MS, c = self.committee(lambda i, cmd, req: {"message": msgs[i]})
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            got = c.check_request("r1", {"type": "checkpoint"}, None)
        self.assertEqual(got, [bytes.fromhex("aa")] * 5)
        self.assertIn("members derived different messages (member2", out.getvalue())

    def test_scrub_if_new_key_in_force_is_true_only_when_every_member_scrubbed(self):
        refuse = {1}
        def behave(i, cmd, req):
            self.assertEqual((cmd, req.get("when")), ("scrub", "new_key_in_force"))
            if i in refuse:
                raise MS.MemberError("Refused: the new key is not in force on this node")
            return {"scrubbed": []}
        MS, c = self.committee(behave)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertFalse(c.scrub_if_new_key_in_force())
            refuse.clear()
            self.assertTrue(c.scrub_if_new_key_in_force())

    def test_slot_is_seeded_from_the_members_last_slot(self):
        """Review fix 4: a restarted scheduler continues after the members' last slot."""
        last = [3, None, 7]
        MS, c = self.committee(lambda i, cmd, req: {"last_slot": last[i]} if cmd == "status" else {})
        self.assertEqual(c.next_slot(), 8)
        self.assertEqual(c.next_slot(), 9)
        last[:] = [None] * 3
        MS, c = self.committee(lambda i, cmd, req: {"last_slot": last[i]} if cmd == "status" else {})
        self.assertEqual(c.next_slot(), 0)

    def test_certified_needs_every_members_node(self):
        answers = {"certified": [True, True, False]}
        def behave(i, cmd, req):
            self.assertEqual((cmd, req["tower_epoch"]), ("status", 4))
            if answers.get("error") == i:
                raise MS.MemberError("node down")
            return {"certified": answers["certified"][i]}
        MS, c = self.committee(behave)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertFalse(c.certified(4, wait_s=0))
            answers["certified"] = [True] * 3
            self.assertTrue(c.certified(4, wait_s=0))
            answers["error"] = 2
            self.assertFalse(c.certified(4, wait_s=0))

    def test_quorum_check_needs_every_seat_serving_the_same_key(self):
        """Task 8a step 2: every member's self-check serves this key; anything else is no quorum."""
        key_id = "ab" * 32
        replies = [{"serve": True, "key": "current", "key_id_hex": key_id} for _ in range(3)]
        error = {}
        def behave(i, cmd, req):
            self.assertEqual((cmd, req), ("self-check", {"epoch": 0}))
            if error.get("member") == i:
                raise MS.MemberError(f"member{i}: Refused: RECOVERY_KEY_MISMATCH")
            return dict(replies[i]) if isinstance(replies[i], dict) else replies[i]
        MS, c = self.committee(behave)
        self.assertEqual(c.quorum_check(key_id), {"ok": True, "members": 3})
        replies[1]["key"] = "pending"  # an incoming committee
        self.assertTrue(c.quorum_check(key_id)["ok"])
        error["member"] = 2  # missing seat or refusal
        got = c.quorum_check(key_id)
        self.assertFalse(got["ok"])
        self.assertIn("RECOVERY_KEY_MISMATCH", got["error"])
        error.clear()
        replies[0]["key_id_hex"] = "cd" * 32
        self.assertFalse(c.quorum_check(key_id)["ok"])
        replies[0]["key_id_hex"] = key_id
        replies[2]["serve"] = False
        self.assertFalse(c.quorum_check(key_id)["ok"])
        replies[2]["serve"] = "yes"  # only the literal True serves
        self.assertFalse(c.quorum_check(key_id)["ok"])
        replies[2]["serve"] = True
        replies[1] = "garbage"
        self.assertFalse(c.quorum_check(key_id)["ok"])
        replies[1] = {"serve": True, "key_id_hex": key_id.upper()}
        self.assertTrue(c.quorum_check(key_id)["ok"])  # P2-R62: ids compared lowercase
        self.assertFalse(c.quorum_check("")["ok"])  # no expected key: never a quorum
        for r in replies[0], replies[2]:
            r["key_id_hex"] = ""
        replies[1] = {"serve": True, "key_id_hex": ""}
        self.assertFalse(c.quorum_check("")["ok"])  # not even when the replies are empty too

    def test_rotation_signed_if_any_member_signed_one(self):
        flags = [False, True, False]
        MS, c = self.committee(lambda i, cmd, req: {"rotation_signed": flags[i]})
        self.assertTrue(c.rotation_signed())
        flags[1] = False
        self.assertFalse(c.rotation_signed())

    def test_submit_keeps_each_members_outcome_when_one_errors(self):
        def behave(i, cmd, req):
            if i == 1:
                raise MS.MemberError("node RPC broadcast_tx_sync: refused")
            return {"outcome": "admitted", "done": True, "code": 0}
        MS, c = self.committee(behave)
        got = c.submit("r1")
        self.assertEqual([o["outcome"] for o in got], ["admitted", "error", "admitted"])
        self.assertIn("refused", got[1]["error"])


class MembersDevRosterTest(unittest.TestCase):
    def setup(self, d, *extra):
        return subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", d, "--powers", "1,1,1",
                               "--seats", "3", "--mpspdz", d, *extra], capture_output=True, text=True)

    @unittest.skipUnless(CLI.exists(), "needs the CLI for dev-keygen")
    def test_an_outgoing_setup_pins_the_incoming_roster_by_address(self):
        """Task 7 step 6: B (4 validators) writes its roster with validator addresses; A (3, the
        outgoing committee) reuses it, joiner included, and takes rotations by incoming quorum."""
        with tempfile.TemporaryDirectory() as d:
            a, b = pathlib.Path(d) / "a", pathlib.Path(d) / "b"
            dyt = ["--finality", "dytallix", "--epoch-length", "7", "--rpc", "http://127.0.0.1:1"]
            p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(b), "--powers",
                                "1,1,1,1", "--seats", "4", "--mpspdz", d, *dyt,
                                "--validator-addresses", "A1,A2,A3,A4"], capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            roster_b = json.loads((b / "roster.json").read_text())
            self.assertEqual([e["validator_address"] for e in roster_b["validators"]], ["A1", "A2", "A3", "A4"])
            p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(a), "--powers",
                                "1,1,1", "--seats", "4", "--mpspdz", d, *dyt, "--validator-addresses", "A1,A2,A3",
                                "--rotation-key-source", "incoming-quorum", "--roster-from", str(b)],
                               capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertEqual(json.loads((a / "roster.json").read_text()), roster_b)
            for i in range(4):
                self.assertEqual((a / f"roster-key-{i}").read_text(), (b / f"roster-key-{i}").read_text())
                self.assertEqual(os.stat(a / f"roster-key-{i}").st_mode & 0o777, 0o600)
            cfg = json.loads((a / "member-0.json").read_text())
            self.assertEqual(cfg["rotation_key_source"], "incoming-quorum")
            # the daemon's attempt windows are pinned alike in every member (whole-branch review)
            self.assertEqual({k: cfg[k] for k in ("max_attempts", "attempt_blocks", "attempt_start_slack",
                                                  "phase_timeout_s")},
                             {"max_attempts": 64, "attempt_blocks": 150, "attempt_start_slack": 2,
                              "phase_timeout_s": 3600})
            m = M.Member(a / "member-0.json")  # the 4-entry roster is accepted for a 3-validator set
            self.assertEqual(set(m.roster_addresses), {"A1", "A2", "A3", "A4"})
            p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "setup", str(pathlib.Path(d) / "c"),
                                "--powers", "1,1,1,1,1", "--seats", "5", "--mpspdz", d, *dyt,
                                "--validator-addresses", "A1,A2,A3,A4,A5", "--roster-from", str(b)],
                               capture_output=True, text=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("pins 4 validators, fewer than 5", p.stderr)

    @unittest.skipUnless(CLI.exists(), "needs the CLI for dev-keygen")
    def test_roster_keys_are_private_and_pinned_under_mldsa_votes(self):
        with tempfile.TemporaryDirectory() as d:
            p = self.setup(d, "--roster")
            self.assertEqual(p.returncode, 0, p.stderr)
            for i in range(3):
                self.assertEqual(os.stat(pathlib.Path(d) / f"roster-key-{i}").st_mode & 0o777, 0o600)
                cfg = json.loads((pathlib.Path(d) / f"member-{i}.json").read_text())
                self.assertEqual((cfg["finality"], cfg["roster"], cfg["roster_key"]),
                                 ("mldsa-votes", "roster.json", f"roster-key-{i}"))

    @unittest.skipUnless(CLI.exists(), "needs the CLI for dev-keygen")
    def test_dytallix_setup_is_checked_before_any_key_is_written(self):
        with tempfile.TemporaryDirectory() as d:
            p = self.setup(d, "--finality", "dytallix", "--epoch-length", "7")
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("--rpc unless --rpc-of", p.stderr)
            self.assertFalse(list(pathlib.Path(d).glob("roster-key-*")))
            rpc_of = [x for i in range(3) for x in ("--rpc-of", f"{i}=http://127.0.0.1:1")]
            for addresses in ([], ["--validator-addresses", "A1,A2"], ["--validator-addresses", "A1,,A3"]):
                p = self.setup(d, "--finality", "dytallix", "--epoch-length", "7", *rpc_of, *addresses)
                self.assertNotEqual(p.returncode, 0)
                self.assertIn("--validator-addresses, one per validator", p.stderr)
                self.assertFalse(list(pathlib.Path(d).glob("roster-key-*")))
            p = self.setup(d, "--finality", "dytallix", "--epoch-length", "7", *rpc_of,
                           "--validator-addresses", "A1,A2,A3")
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertEqual([json.loads((pathlib.Path(d) / f"member-{i}.json").read_text())["validator_address"]
                              for i in range(3)], ["A1", "A2", "A3"])

    @unittest.skipUnless(CLI.exists(), "needs the CLI for dev-keygen")
    def test_dytallix_setup_pins_own_keygen_and_rotation_requests_carry_the_task_6_fields(self):
        with tempfile.TemporaryDirectory() as d:
            p = self.setup(d, "--finality", "dytallix", "--epoch-length", "7", "--rpc", "http://127.0.0.1:1",
                           "--validator-addresses", "A1,A2,A3")
            self.assertEqual(p.returncode, 0, p.stderr)
            cfg = json.loads((pathlib.Path(d) / "member-0.json").read_text())
            self.assertEqual(cfg["rotation_key_source"], "own-keygen")
            a, b = pathlib.Path(d) / "svc-a", pathlib.Path(d) / "svc-b"
            b.mkdir()
            (b / "public_key.hex").write_text("ab" * 1952 + "\n")
            argv = [sys.executable, str(SCRIPTS / "members_dev.py"), "submit", d, str(a), "000-rotation", "rotation"]
            p = subprocess.run(argv + ["--effective-epoch", "6", "--incoming-epoch", "1", "--new-key-from", str(b)],
                               capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertEqual(json.loads((a / "inbox" / "000-rotation.json").read_text()),
                             {"type": "rotation", "effective_epoch": 6, "new_public_key": "ab" * 1952,
                              "incoming_epoch": 1})
            p = subprocess.run(argv + ["--effective-epoch", "6", "--new-key-from", str(b)], capture_output=True, text=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("--incoming-epoch", p.stderr)
            p = subprocess.run(argv + ["seed", "--effective-epoch", "6", "--incoming-epoch", "1", "--new-key-from", str(b)],
                               capture_output=True, text=True)  # with the legacy seed too
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("and no seed", p.stderr)
            p = subprocess.run(argv[:-1] + ["checkpoint", "7"], capture_output=True, text=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("dytallix checkpoints carry the node's block data", p.stderr)

    @unittest.skipUnless(CLI.exists(), "needs the CLI for dev-keygen")
    def test_mldsa_votes_submit_still_needs_its_argument_and_signers(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(self.setup(d).returncode, 0)
            p = subprocess.run([sys.executable, str(SCRIPTS / "members_dev.py"), "submit", d, d + "/svc", "x",
                                "checkpoint", "7"], capture_output=True, text=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("--signers", p.stderr)


class DevNodeTest(unittest.TestCase):
    """dev_node.py: the long-running stand-in node rereads its state file and records txs."""

    def test_fixture_state_serves_blocks_h_to_h2_and_sets_h_and_h1(self):
        # P2-R69: a certificate at h needs blocks h, h+1, h+2 and the sets at h and h+1
        state = DN.fixture_state(FIXTURES, "h3", 3)
        self.assertEqual(state, {
            "blocks": {"3": str(FIXTURES / "h3-header.json"), "4": str(FIXTURES / "h3-block.json"),
                       "5": str(FIXTURES / "h4-block.json")},
            "validators": {"3": str(FIXTURES / "h3-validators.json"),
                           "4": str(FIXTURES / "h4-validators.json")}})
        # a capture with its own -next-* files uses them, not h<h+1>
        final = DN.fixture_state(FIXTURES, FINAL_H24172, 24172)
        self.assertEqual(final["blocks"]["24174"], str(FIXTURES / f"{FINAL_H24172}-next-block.json"))
        self.assertEqual(final["validators"]["24173"], str(FIXTURES / f"{FINAL_H24172}-next-validators.json"))
        # no block h+2 to serve: a configuration error, not a node that cannot certify
        with self.assertRaises(FileNotFoundError):
            DN.fixture_state(FIXTURES, "h7", 7)

    def test_file_node_serves_a_fixture_state(self):
        with tempfile.TemporaryDirectory() as d:
            path = pathlib.Path(d) / "node.json"
            path.write_text(json.dumps({"network": TOWER_CHAIN, "latest_block_height": 5,
                                        **DN.fixture_state(FIXTURES, "h3", 3)}))
            node = DN.FileNode(path)
            self.addCleanup(node.close)
            get = lambda p: urllib.request.urlopen(node.url + p).read()  # noqa: E731
            self.assertEqual(get("/block?height=5"), (FIXTURES / "h4-block.json").read_bytes())
            served = json.loads(get("/validators?height=4&page=1&per_page=100"))["result"]
            expected = json.loads((FIXTURES / "h4-validators.json").read_text())["result"]
            self.assertEqual(served["validators"], expected["validators"])

    def test_file_node_rereads_its_state_and_records_transactions(self):
        with tempfile.TemporaryDirectory() as d:
            state = pathlib.Path(d) / "node.json"
            state.write_text(json.dumps({"network": "c", "latest_block_height": 9, "tower": {"frozen": False},
                                         "keys": None}))
            node = DN.FileNode(state)
            self.addCleanup(node.close)
            def get(path):  # a JSON-RPC error comes with HTTP 500, as from CometBFT
                try:
                    return json.loads(urllib.request.urlopen(node.url + path).read())
                except urllib.error.HTTPError as e:
                    self.assertEqual(e.code, 500)
                    return json.loads(e.read())
            self.assertEqual(get("/status")["result"]["node_info"]["network"], "c")
            self.assertIn("error", get('/abci_query?path="/tower/keys"'))  # absent: an RPC error
            state.write_text(json.dumps({"network": "c", "tower": {"frozen": True}, "keys": {"pending": None}}))
            value = get('/abci_query?path="/tower/keys"')["result"]["response"]["value"]
            self.assertEqual(json.loads(base64.b64decode(value)), {"pending": None})
            self.assertEqual(get("/broadcast_tx_sync?tx=0xab")["result"]["code"], 0)
            self.assertEqual((pathlib.Path(str(state) + ".txs")).read_text(), "0xab\n")


# ---------------------------------------------------------------- batches (proposed P2-R89)

def ctilde_lines(c_tildes):
    """Phase a stdout opening c~ for S attempts (S = len(c_tildes))."""
    if len(c_tildes) == 1:
        return "".join(f"ctilde_byte {b}\n" for b in c_tildes[0])
    return "".join(f"ctilde_byte_{s} {b}\n" for s, c in enumerate(c_tildes) for b in c)


class BatchPortsTest(unittest.TestCase):
    """b independent S-attempt batches per window: each batch's party block is derived from the
    slot, disjoint from the others' and from the previous slot's, inside the MPC epoch's half."""

    def test_one_batch_is_todays_derivation(self):
        for n in (3, 4, 15, 60, 255):
            for epoch in (0, 1, 7):
                for slot in range(0, 300, 7):
                    self.assertEqual(M.session_ports(epoch, slot, n, 28000, 32000),
                                     M.session_ports(epoch, slot, n, 28000, 32000, batch=0, batches=1))

    def test_batches_are_disjoint_in_range_and_rotate(self):
        lo, hi, n, b = 28000, 32000, 60, 2  # the gate's range and n (63 seats)
        half = (hi - lo + 1) // 2
        for epoch in (0, 1):
            first = lo + (epoch % 2) * half
            for slot in range(16, 400):
                blocks = [set(range(M.session_ports(epoch, slot, n, lo, hi, batch=j, batches=b),
                                    M.session_ports(epoch, slot, n, lo, hi, batch=j, batches=b) + n))
                          for j in range(b)]
                previous = [set(range(M.session_ports(epoch, slot - 1, n, lo, hi, batch=j, batches=b),
                                      M.session_ports(epoch, slot - 1, n, lo, hi, batch=j, batches=b) + n))
                            for j in range(b)]
                self.assertFalse(blocks[0] & blocks[1])
                for block in blocks:
                    self.assertTrue(first <= min(block) and max(block) < first + half)
                    self.assertLess(max(block), M.EPHEMERAL_LOW)
                    self.assertFalse(block & (previous[0] | previous[1]))

    def test_a_range_too_small_for_the_batches_is_refused(self):
        # 1000 ports: a half of 500 holds 3 runs of 128 parties, but only one of 2 x 129 ports
        M.session_ports(0, 0, 128, 20000, 20999)
        with self.assertRaisesRegex(ValueError, "2 batches"):
            M.session_ports(0, 0, 128, 20000, 20999, batch=1, batches=2)


class BatchMemberTest(unittest.TestCase):
    """batches = b: phases a and b run b independent S-attempt MPC batches at once, each in its own
    work directory (own Persistence: its own mask, fresh flag and c~; copies of the key shares
    taken at keygen) on its own port block; the request is signed by the lowest accepting batch
    over a clean prefix (every lower batch run completed and rejected)."""

    def setUp(self):
        import mldsa65_ref as R
        self.R = R
        self.dir = tempfile.TemporaryDirectory()
        self.key = R.keygen_from_seed(bytes(range(32)))
        self.message = b"tower message"
        self.mu = R.message_representative(self.key["tr"], self.message)
        rho_pp = R.shake256(self.key["k_seed"] + bytes(32) + self.mu, 64)
        self.results, kappa = [], 0
        while len(self.results) < 2:  # two different accepted attempts: two valid signatures
            result = R.attempt(self.key, self.mu, R.expand_mask(rho_pp, kappa))
            if result["accept"]:
                self.results.append(result)
            kappa += R.L

    def tearDown(self):
        self.dir.cleanup()

    def member(self, batches=2, parallel=1, stage="keyed", copies=True):
        R, k = self.R, self.key
        self.made = getattr(self, "made", 0) + 1
        members = [make_member(self.dir.name, i, [1, 1, 1], 3, state=f"st-{self.made}-{i}",
                               parallel=parallel, batches=batches) for i in range(3)]
        manifest = manifest_of(members)
        for m in members:
            m.install_manifest({"epoch": 0, "manifest": manifest})
        m = members[0]
        state = m.load(0)
        state.update({
            "stage": stage, "rho": k["rho"].hex(),
            "compiled": {m.name(p)[0]: "h" for p in ("coin", "keygen", "a", "b")},
            "requests": {"r1": {"type": "checkpoint", "height": 5, "message": self.message.hex(),
                                "mu": self.mu.hex(), "signed": False}}})
        if stage == "keyed":
            state["t"] = [(k["t1"][i][j] * (1 << R.D) + k["t0"][i][j]) % R.Q for i in range(R.K) for j in range(R.N)]
        m.save(state)
        (m.work(0) / "Persistence" / "Transactions-P0.data").write_bytes(b"key shares")
        if copies and stage == "keyed":
            m.copy_key_shares(0)
        return m

    def sig_stdout(self, line, result):
        flat_z = [c for poly in result["z"] for c in poly]
        flat_h = [int(b) for poly in result["h"] for b in poly]
        return f"{line}\nz [{', '.join(map(str, flat_z))}]\nh [{', '.join(map(str, flat_h))}]\n"

    def fake(self, m, outcomes, seen):
        """launch_batches stand-in: outcomes[j] = (stdout, code) for batch j's parties."""
        def launch_batches(epoch, state, prog, runs, timeout):
            seen.extend(runs)
            return [([(outcomes[r["batch"]][0], "")] * len(m.parties),
                     [outcomes[r["batch"]][1]] * len(m.parties), 0.1) for r in runs]
        return mock.patch.object(m, "launch_batches", side_effect=launch_batches)

    def phase_a(self, m, outcomes, slot=16):
        seen = []
        with self.fake(m, outcomes, seen):
            return m.run({"epoch": 0, "phase": "a", "slot": slot, "request_id": "r1"}), seen

    def phase_b(self, m, batches_c, outcomes, slot=17):
        state = m.load(0)
        state["pending"] = {"request_id": "r1", "batches": {str(j): [c.hex() for c in cs]
                                                            for j, cs in batches_c.items()}}
        m.save(state)
        seen = []
        with self.fake(m, outcomes, seen):
            return m.run({"epoch": 0, "phase": "b", "slot": slot, "request_id": "r1"}), seen

    def expected(self, result):
        return self.R.sig_encode(result["c_tilde"], result["z"], result["h"]).hex()

    def test_config_and_enroll(self):
        with self.assertRaisesRegex(ValueError, "batches"):
            make_member(self.dir.name, 0, [1, 1, 1], 3, state="bad", batches=0)
        one = make_member(self.dir.name, 0, [1, 1, 1], 3, state="one")
        self.assertNotIn("batches", one.enroll({"epoch": 0}))  # batches = 1: today's reply
        two = make_member(self.dir.name, 0, [1, 1, 1], 3, state="two", batches=2)
        self.assertEqual(two.enroll({"epoch": 0})["batches"], 2)

    def test_disagreeing_batches_are_refused_by_the_coordinator(self):
        import members as MS
        replies = [make_member(self.dir.name, i, [1, 1, 1], 3, state=f"c{i}", batches=2 if i else 1)
                   .enroll({"epoch": 0}) for i in range(3)]
        c = ParallelAgreementTest.committee(None, replies)
        c.parties = 3
        with self.assertRaisesRegex(MS.MemberError, "batches"):
            c.enroll()

    def test_phase_a_runs_every_batch_at_once_with_its_own_ports_and_directory(self):
        R = self.R
        m = self.member(parallel=4)
        c = [[bytes([16 * j + s]) * R.CTILDE_BYTES for s in range(4)] for j in range(2)]
        reply, seen = self.phase_a(m, {0: (ctilde_lines(c[0]), 0), 1: (ctilde_lines(c[1]), 0)})
        self.assertEqual([r["batch"] for r in seen], [0, 1])
        self.assertEqual(seen[0]["work"], m.work(0))
        self.assertNotEqual(seen[0]["work"], seen[1]["work"])
        self.assertEqual([r["port_base"] for r in seen],
                         [M.session_ports(0, 16, 3, 20000, 20999, batch=j, batches=2) for j in range(2)])
        bits = [(byte >> b) & 1 for byte in self.mu for b in range(8)]
        for r in seen:  # same mu in every batch
            self.assertEqual(r["inputs"], {p: bits for p in m.parties})
        state = m.load(0)
        self.assertEqual(state["pending"], {"request_id": "r1", "batches": {
            str(j): [x.hex() for x in c[j]] for j in range(2)}})
        self.assertEqual(state["requests"]["r1"]["attempts"], 8)  # S x batches
        log = [json.loads(line) for line in (m.epoch_dir(0) / "ports.log").read_text().splitlines()]
        self.assertEqual([(e["slot"], e["batch"]) for e in log], [(16, 0), (16, 1)])
        self.assertEqual(len({e["port_base"] for e in log}), 2)
        self.assertTrue(all(r["code"] == 0 for r in reply["parties"].values()))

    def test_phase_a_keeps_only_the_batches_that_completed(self):
        R = self.R
        m = self.member()
        c1 = bytes([9]) * R.CTILDE_BYTES
        reply, _ = self.phase_a(m, {0: ("", 1), 1: (ctilde_lines([c1]), 0)})
        self.assertEqual(m.load(0)["pending"]["batches"], {"1": [c1.hex()]})
        self.assertEqual(m.load(0)["requests"]["r1"]["attempts"], 1)
        self.assertTrue(all(r["code"] == 0 for r in reply["parties"].values()))  # the window goes on
        reply, _ = self.phase_a(m, {0: ("", 1), 1: ("", 1)}, slot=18)
        self.assertNotIn("pending", m.load(0))
        self.assertTrue(any(r["code"] != 0 for r in reply["parties"].values()))

    def test_phase_a_without_key_share_copies_is_refused(self):
        m = self.member(copies=False)
        with self.assertRaisesRegex(M.Refused, "key shares"):
            self.phase_a(m, {})

    def test_keygen_copies_the_key_shares_into_every_batch(self):
        R = self.R
        m = self.member(stage="coined")
        t = [(self.key["t1"][i][j] * (1 << R.D) + self.key["t0"][i][j]) % R.Q
             for i in range(R.K) for j in range(R.N)]

        def launch(epoch, state, prog, port_base, inputs, public, timeout=0):
            (m.work(0) / "Persistence" / "Transactions-P0.data").write_bytes(b"fresh key shares")
            return [(f"keygen_t [{', '.join(map(str, t))}]\n", "")], [0], 0.1
        with mock.patch.object(m, "launch", side_effect=launch):
            reply = m.run({"epoch": 0, "phase": "keygen", "slot": 1})
        self.assertEqual(bytes.fromhex(reply["public_key"]), self.key["public_key"])
        copy = m.batch_work(0, 1) / "Persistence" / "Transactions-P0.data"
        self.assertEqual(copy.read_bytes(), b"fresh key shares")
        self.assertFalse(copy.is_symlink())

    def test_lowest_accepting_batch_signs(self):
        R = self.R
        decoy = bytes([7]) * R.CTILDE_BYTES
        r0, r1 = self.results
        both = {0: (self.sig_stdout("accept 1", r0), 0), 1: (self.sig_stdout("accept 1", r1), 0)}
        m = self.member()
        reply, seen = self.phase_b(m, {0: [r0["c_tilde"]], 1: [r1["c_tilde"]]}, both)
        self.assertEqual((reply["accepted"], reply["batch"]), (True, 0))
        self.assertEqual(reply["signature"], self.expected(r0))  # the second signature is not taken
        record = m.load(0)["requests"]["r1"]
        self.assertEqual(record["signature"], self.expected(r0))
        self.assertEqual(record["batch_outcomes"], [{"slot": 17, "accept_index": {"0": 1, "1": 1}, "batch": 0}])
        # each batch's phase b gets its own c~ (and challenge) as public input
        for r, c in zip(seen, (r0["c_tilde"], r1["c_tilde"])):
            self.assertEqual(r["public"], self.public_b(c))
        m = self.member()
        rejected = {0: ("accept 0\n", 0), 1: (self.sig_stdout("accept 1", r1), 0)}
        reply, _ = self.phase_b(m, {0: [decoy], 1: [r1["c_tilde"]]}, rejected)
        self.assertEqual((reply["accepted"], reply["batch"]), (True, 1))
        self.assertEqual(reply["signature"], self.expected(r1))
        self.assertTrue(R.verify(self.key["public_key"], self.message, bytes.fromhex(reply["signature"])))

    def public_b(self, c_tilde):
        import run_committee_signing as RCS
        R = self.R
        c_hat = R.ntt(R.sample_in_ball(c_tilde))
        return RCS.flatten(self.key["t0"]) + RCS.challenge_public(
            c_tilde, c_hat, [R.poly_mul(c_hat, p) for p in self.key["t0"]])

    def test_an_aborted_lower_batch_stops_the_choice(self):
        """Security with abort: batch 0 may abort on this member and open on another. Signing
        batch 1 here could then send a different certificate than theirs: sign nothing."""
        r0, r1 = self.results
        m = self.member()
        reply, _ = self.phase_b(m, {0: [r0["c_tilde"]], 1: [r1["c_tilde"]]},
                                {0: ("", 1), 1: (self.sig_stdout("accept 1", r1), 0)})
        self.assertFalse(reply["accepted"])
        self.assertNotIn("signature", reply)
        self.assertTrue(any(r["code"] != 0 for r in reply["parties"].values()))
        record = m.load(0)["requests"]["r1"]
        self.assertFalse(record["signed"])
        self.assertNotIn("pending", m.load(0))

    def test_a_batch_whose_phase_a_failed_is_not_run_and_does_not_block(self):
        r1 = self.results[1]
        m = self.member()
        reply, seen = self.phase_b(m, {1: [r1["c_tilde"]]}, {1: (self.sig_stdout("accept 1", r1), 0)})
        self.assertEqual([r["batch"] for r in seen], [1])
        self.assertEqual((reply["accepted"], reply["batch"]), (True, 1))
        self.assertEqual(reply["signature"], self.expected(r1))

    def test_no_batch_accepting_is_a_completed_rejection(self):
        R = self.R
        decoy = bytes([7]) * R.CTILDE_BYTES
        m = self.member()
        reply, _ = self.phase_b(m, {0: [decoy], 1: [decoy]}, {0: ("accept 0\n", 0), 1: ("accept 0\n", 0)})
        self.assertFalse(reply["accepted"])
        self.assertTrue(all(r["code"] == 0 for r in reply["parties"].values()))
        self.assertEqual(m.load(0)["requests"]["r1"]["batch_outcomes"][0]["accept_index"], {"0": 0, "1": 0})

    def test_launch_batches_starts_every_batch_before_waiting(self):
        m = self.member()
        calls = []
        run = {"work": m.work(0), "port_base": 20000, "inputs": {}, "public": []}
        with mock.patch.object(m, "start", side_effect=lambda *a: calls.append("start") or ("started",)), \
                mock.patch.object(m, "collect", side_effect=lambda s, t: calls.append("collect") or ([], [], 0)):
            m.launch_batches(0, {}, "prog", [run, run], 10)
        self.assertEqual(calls, ["start", "start", "collect", "collect"])

    def test_scrub_removes_the_batch_copies(self):
        m = self.member()
        batch = m.batch_work(0, 1)
        (batch / "Player-Data" / "Input-P0-0").write_text("mu bits")
        (batch / "Player-Data" / "Memory-B-P0").write_text("memory")
        reply = m.scrub({"epoch": 0})
        for rel in ("Persistence/Transactions-P0.data", "Player-Data/Input-P0-0", "Player-Data/Memory-B-P0"):
            self.assertFalse((batch / rel).exists(), rel)
            self.assertIn(f"mp-spdz-batch-1/{rel}", reply["scrubbed"])
        self.assertIn("Persistence/Transactions-P0.data", reply["scrubbed"])  # batch 0, as today
        self.assertTrue((m.work(0) / "Player-Data" / "P0.pem").exists())


if __name__ == "__main__":
    unittest.main()
