"""Dytallix tower vectors: the copied fixture's sync check and the mu-path fixture.

* check_vectors_sync.py exits 0 on identical bytes, 1 on drift, 2 when the
  public file is missing.
* ref_mu_signature.json is exactly what the committee reference signer
  (mldsa65_ref.py, mu = SHAKE256(tr || 0x00 0x00 || M)) produces today over the
  certificate_valid vector message; tests/dytallix_wire.rs checks the same
  fixture is the deterministic pure FIPS 204 (empty context) signature.
"""

import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
SCRIPTS = REPO / "scripts" / "dytallix"
SYNC = SCRIPTS / "check_vectors_sync.py"
FIXTURES = REPO / "tests" / "fixtures" / "dytallix"

sys.path.insert(0, str(SCRIPTS))
import mu_fixture  # noqa: E402


def run_sync(*args):
    return subprocess.run([sys.executable, "-I", str(SYNC), *args],
                          capture_output=True, text=True).returncode


class VectorsSyncTest(unittest.TestCase):
    def test_identical_copy_exits_0(self):
        with tempfile.TemporaryDirectory() as d:
            public = pathlib.Path(d) / "tower_vectors.json"
            public.write_bytes((FIXTURES / "tower_vectors.json").read_bytes())
            self.assertEqual(run_sync(str(public)), 0)

    def test_drift_exits_1(self):
        with tempfile.TemporaryDirectory() as d:
            public = pathlib.Path(d) / "tower_vectors.json"
            public.write_bytes((FIXTURES / "tower_vectors.json").read_bytes() + b"\n")
            self.assertEqual(run_sync(str(public)), 1)

    def test_missing_public_file_exits_2(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(run_sync(str(pathlib.Path(d) / "absent.json")), 2)

    def test_strict_missing_public_file_exits_1(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(run_sync("--strict", str(pathlib.Path(d) / "absent.json")), 1)

    def test_strict_identical_copy_exits_0(self):
        with tempfile.TemporaryDirectory() as d:
            public = pathlib.Path(d) / "tower_vectors.json"
            public.write_bytes((FIXTURES / "tower_vectors.json").read_bytes())
            self.assertEqual(run_sync("--strict", str(public)), 0)


class MuFixtureTest(unittest.TestCase):
    def test_fixture_is_what_the_reference_signer_produces(self):
        recorded = json.loads((FIXTURES / "ref_mu_signature.json").read_text())
        self.assertEqual(mu_fixture.build(), recorded)

    def test_reference_mu_is_tr_00_00_message(self):
        key = mu_fixture.R.keygen_from_seed(mu_fixture.SEED)
        message = bytes.fromhex(mu_fixture.build()["message_hex"])
        self.assertEqual(mu_fixture.R.message_representative(key["tr"], message),
                         mu_fixture.R.shake256(key["tr"] + b"\x00\x00" + message, 64))


if __name__ == "__main__":
    unittest.main()
