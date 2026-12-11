"""G7: key shares at rest (share_vault.py) with the local-file KMS. AwsKMS is not tested here."""

import os
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts" / "committee_signing"))
import share_vault as V  # noqa: E402


class VaultTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = pathlib.Path(self.tmp.name)
        self.kms = V.LocalFileKMS(root / "master.key")
        self.epoch_dir = root / "state" / "epoch-3"
        self.work = self.epoch_dir / "mp-spdz"
        self.batch = self.epoch_dir / "mp-spdz-batch-1"
        self.files = {self.work / "Persistence" / "Transactions-MSp-P0.data": b"share zero " * 50,
                      self.batch / "Persistence" / "Transactions-MSp-P0.data": b"batch copy " * 50,
                      self.work / "Persistence" / "mask-P0": b"mask"}
        for f, data in self.files.items():
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(data)
        (self.work / "Player-Data").mkdir()
        (self.work / "Player-Data" / "P0.pem").write_text("not a share")
        self.vault = V.Vault(self.kms, "chain-1", 3, self.epoch_dir)

    def roots(self):
        return [self.work, self.batch]

    def test_seal_removes_plaintext_and_unseal_restores_it(self):
        sealed = self.vault.seal(self.roots())
        self.assertEqual(len(sealed), 3)
        for f in self.files:
            self.assertFalse(f.exists())
        self.assertTrue((self.work / "Player-Data" / "P0.pem").exists())  # not a share
        for blob in (self.epoch_dir / "vault").rglob("*.enc"):
            for data in self.files.values():
                self.assertNotIn(data[:10], blob.read_bytes())
        fresh = V.Vault(V.LocalFileKMS(pathlib.Path(self.tmp.name) / "master.key"), "chain-1", 3, self.epoch_dir)
        self.assertEqual(len(fresh.unseal()), 3)  # a restarted member
        for f, data in self.files.items():
            self.assertEqual(f.read_bytes(), data)
            self.assertEqual(f.stat().st_mode & 0o777, 0o600)

    def test_a_run_after_unseal_is_resealed_with_the_newer_share(self):
        self.vault.seal(self.roots())
        self.vault.unseal()
        target = next(iter(self.files))
        target.write_bytes(b"after phase a")
        self.vault.seal(self.roots())
        self.vault.unseal()
        self.assertEqual(target.read_bytes(), b"after phase a")

    def test_crash_leftover_plaintext_is_resealed(self):
        self.vault.seal(self.roots())
        self.vault.unseal()  # a run started and the member crashed: plaintext left behind
        self.assertEqual(len(self.vault.seal(self.roots())), 3)
        self.assertFalse(any(f.exists() for f in self.files))

    def test_unseal_refuses_over_plaintext(self):
        self.vault.seal(self.roots())
        self.vault.unseal()
        with self.assertRaisesRegex(V.VaultError, "plaintext already present"):
            self.vault.unseal()

    def test_another_epoch_or_chain_or_path_does_not_open(self):
        self.vault.seal(self.roots())
        for chain, epoch in (("chain-2", 3), ("chain-1", 4)):
            with self.subTest(chain=chain, epoch=epoch), self.assertRaises(V.VaultError):
                V.Vault(self.kms, chain, epoch, self.epoch_dir).unseal()
        files = self.epoch_dir / "vault" / "files"
        a = files / "mp-spdz" / "Persistence" / "Transactions-MSp-P0.data.enc"
        b = files / "mp-spdz-batch-1" / "Persistence" / "Transactions-MSp-P0.data.enc"
        a_bytes, b_bytes = a.read_bytes(), b.read_bytes()
        a.write_bytes(b_bytes)  # a swapped file: its path is bound in
        b.write_bytes(a_bytes)
        with self.assertRaisesRegex(V.VaultError, "does not open"):
            V.Vault(self.kms, "chain-1", 3, self.epoch_dir).unseal()

    def test_a_tampered_file_does_not_open(self):
        self.vault.seal(self.roots())
        f = next((self.epoch_dir / "vault" / "files").rglob("*.enc"))
        blob = bytearray(f.read_bytes())
        blob[-1] ^= 1
        f.write_bytes(bytes(blob))
        with self.assertRaisesRegex(V.VaultError, "does not open"):
            V.Vault(self.kms, "chain-1", 3, self.epoch_dir).unseal()

    def test_destroy_is_the_erasure(self):
        self.vault.seal(self.roots())
        gone = self.vault.destroy()
        self.assertIn("data-key.wrapped", gone)
        self.assertFalse(any(p.is_file() for p in (self.epoch_dir / "vault").rglob("*")))
        after = V.Vault(self.kms, "chain-1", 3, self.epoch_dir)
        self.assertEqual(after.unseal(), [])  # nothing sealed is left to open
        with self.assertRaisesRegex(V.VaultError, "no data key"):
            after.data_key(create=False)

    def test_another_master_key_does_not_unwrap(self):
        self.vault.seal(self.roots())
        other = V.LocalFileKMS(pathlib.Path(self.tmp.name) / "other.key")
        with self.assertRaisesRegex(V.VaultError, "does not unwrap"):
            V.Vault(other, "chain-1", 3, self.epoch_dir).unseal()

    def test_a_readable_master_key_file_is_refused(self):
        path = pathlib.Path(self.tmp.name) / "master.key"
        os.chmod(path, 0o644)
        with self.assertRaisesRegex(V.VaultError, "must not be readable"):
            V.LocalFileKMS(path)

    def test_nothing_to_seal_creates_no_key(self):
        empty = V.Vault(self.kms, "chain-1", 9, pathlib.Path(self.tmp.name) / "state" / "epoch-9")
        self.assertEqual(empty.seal([pathlib.Path(self.tmp.name) / "nowhere"]), [])
        self.assertFalse((pathlib.Path(self.tmp.name) / "state" / "epoch-9" / "vault").exists())

    def test_config(self):
        base = pathlib.Path(self.tmp.name)
        self.assertIsInstance(V.kms_from_config({"kms": "local", "key_file": "k2"}, base), V.LocalFileKMS)
        with self.assertRaisesRegex(V.VaultError, "unknown share_vault kms"):
            V.kms_from_config({"kms": "gcp"}, base)


if __name__ == "__main__":
    unittest.main()
