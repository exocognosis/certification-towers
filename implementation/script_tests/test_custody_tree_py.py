"""Tests for scripts/committee_signing/custody.py (the Python custody tree)."""
import pathlib
import random
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts" / "committee_signing"))
import custody as C  # noqa: E402


class CustodyTreeTest(unittest.TestCase):
    def setUp(self):
        self.shape = C.Shape([9, 5, 3])
        self.secret = C.rand_vec(40)
        self.shares = C.deal(self.shape, self.secret)

    def test_shape(self):
        self.assertEqual(self.shape.leaves, 135)
        self.assertEqual(self.shape.minimal_size(), 5 * 3 * 2)
        self.assertEqual(C.Shape([45, 45, 5]).leaves, 10125)
        self.assertEqual(C.Shape([45, 45, 5]).minimal_size(), 1587)

    def test_minimal_set_reconstructs_and_smaller_does_not(self):
        everyone = set(range(self.shape.leaves))
        coeffs = C.composition(self.shape, everyone)
        self.assertEqual(len(coeffs), self.shape.minimal_size())
        self.assertEqual(list(C.reconstruct(self.shares, coeffs)), self.secret)
        used = {leaf for leaf, _ in coeffs}
        self.assertIsNone(C.composition(self.shape, used - {min(used)}))

    def test_replacement_changes_only_the_gadget_and_keeps_the_secret(self):
        rng = random.Random(7)
        for _ in range(10):
            leaf = rng.randrange(self.shape.leaves)
            before = [list(s) for s in self.shares]
            touched, helpers = C.replace_leaf(self.shape, self.shares, leaf)
            changed = {i for i in range(self.shape.leaves) if list(self.shares[i]) != before[i]}
            self.assertEqual(len(touched), self.shape.leaf_arity)
            self.assertIn(leaf, changed)
            self.assertTrue(changed <= set(touched))
            members = set(range(self.shape.leaves)) - {rng.randrange(self.shape.leaves)} | {leaf}
            coeffs = C.composition(self.shape, members, prefer=[leaf])
            self.assertIn(leaf, {a for a, _ in coeffs})
            self.assertEqual(C.reconstruct(self.shares, coeffs), self.secret)
            stale = [list(s) for s in self.shares]
            stale[leaf] = before[leaf]
            self.assertNotEqual(C.reconstruct(stale, coeffs), self.secret)

    def test_reshare_sums_to_the_secret(self):
        coeffs = C.composition(self.shape, set(range(self.shape.leaves)))
        dealings = {a: self.shares[a] for a, _ in coeffs}
        members = C.reshare(dealings, coeffs, 4)
        total = [sum(col) % C.Q for col in zip(*members)]
        self.assertEqual(total, self.secret)

    def test_seeded_dealing_is_reproducible(self):
        shape = C.Shape([5, 3])
        try:
            C.seed(b"rerun")
            first = C.deal(shape, [1, 2, 3])
            C.seed(b"rerun")
            second = C.deal(shape, [1, 2, 3])
        finally:
            C.seed(None)
        self.assertEqual(first, second)
        self.assertNotEqual(C.deal(shape, [1, 2, 3]), first)


if __name__ == "__main__":
    unittest.main()
