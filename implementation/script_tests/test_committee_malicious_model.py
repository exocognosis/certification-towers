"""Tests for the reference model of the committee's malicious-security check.

scripts/committee_signing/dzk_model.py models degree-t Shamir sharings, the
semi-honest multiplication with an adversary's additive error, openings with
error detection, and the compressed product check over E = F_q[X]/(X^6 - 7).
"""

import math
import pathlib
import random
import sys
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))
import dzk_model as D  # noqa: E402


def committee_with_products(count, n=5, t=2, field=None, corrupt=(), adversary=None, seed=0):
    c = D.Committee(n, t, field=field, corrupt=corrupt, adversary=adversary, seed=seed)
    for _ in range(count):
        c.mul(c.share(c.rng.randrange(c.q)), c.share(c.rng.randrange(c.q)))
    return c


class ErrorAt(D.Adversary):
    """Adds `amount` to the result of the operation with the given label and index."""

    def __init__(self, label, index=0, amount=1):
        self.label, self.index, self.amount, self.seen = label, index, amount, {}

    def _hit(self, label):
        count = self.seen.get(label, 0)
        self.seen[label] = count + 1
        return label == self.label and count == self.index

    def error(self, committee, label):
        return self.amount if self._hit(label) else 0

    def ext_error(self, committee, label):
        return committee.E.lift(self.amount) if self._hit(label) else committee.E.zero


class BadShareAt(D.Adversary):
    def __init__(self, label):
        self.label = label

    def opening(self, committee, label, party, share):
        if label != self.label:
            return share
        if isinstance(share, tuple):
            return committee.E.add(share, committee.E.one)
        return (share + 1) % committee.q


class ExtensionFieldTest(unittest.TestCase):
    def test_x6_minus_7_is_irreducible(self):
        # X^6 - a is irreducible over F_q when 6 | q - 1 and a is neither a square nor a cube.
        self.assertEqual((D.Q - 1) % 6, 0)
        self.assertNotEqual(pow(D.ALPHA, (D.Q - 1) // 2, D.Q), 1)
        self.assertNotEqual(pow(D.ALPHA, (D.Q - 1) // 3, D.Q), 1)

    def test_field_laws(self):
        E, rng = D.Ext(), random.Random(1)
        x3 = (0, 0, 0, 1, 0, 0)
        self.assertEqual(E.mul(x3, x3), E.lift(D.ALPHA))
        for _ in range(20):
            a, b, c = (tuple(rng.randrange(D.Q) for _ in range(6)) for _ in range(3))
            self.assertEqual(E.mul(a, E.mul(b, c)), E.mul(E.mul(a, b), c))
            self.assertEqual(E.mul(a, E.add(b, c)), E.add(E.mul(a, b), E.mul(a, c)))
            self.assertEqual(E.mul(a, E.inv(a)), E.one)


class CheckTest(unittest.TestCase):
    def test_honest_products_pass(self):
        for n, t in ((3, 1), (5, 2), (7, 3)):
            for m in (2, 3, 4):
                c = committee_with_products(41, n, t, seed=n * 10 + m)
                result = c.verify(m=m)
                self.assertEqual(result["tuples"], 41)
                self.assertEqual(c.recorded, [])

    def test_an_error_in_any_product_aborts(self):
        for index in (0, 17, 40):
            c = committee_with_products(41, corrupt={4}, adversary=ErrorAt("mul", index), seed=index)
            with self.assertRaises(D.Abort):
                c.verify(m=2)

    def test_an_error_inside_the_check_aborts(self):
        for label in ("padding", "h1", "h2", "h3"):
            for m in (2, 3):
                if label == f"h{m}":
                    continue  # h(m) comes from the claim, not from a product
                c = committee_with_products(41, corrupt={0}, adversary=ErrorAt(label, 0), seed=7)
                with self.assertRaises(D.Abort, msg=f"{label}, m={m}"):
                    c.verify(m=m)

    def test_an_inconsistent_opening_aborts(self):
        for label in ("coin", "final x", "final z"):
            c = committee_with_products(9, corrupt={2}, adversary=BadShareAt(label))
            with self.assertRaises(D.Abort, msg=label):
                c.verify()

    def test_soundness_at_a_small_field(self):
        """With E = F_97, random errors survive about as often as the bound allows."""
        field, trials, misses, products, m = D.Ext(q=97, k=1, alpha=1), 1500, 0, 15, 2
        bound = D.cost_model(products, m=m, k=1, q=97)["miss_bound"]
        for trial in range(trials):
            rng = random.Random(trial)
            adversary = ErrorAt("mul", rng.randrange(products), rng.randrange(1, 97))
            c = committee_with_products(products, field=field, corrupt={1}, adversary=adversary, seed=trial)
            try:
                c.verify(m=m)
                misses += 1
            except D.Abort:
                pass
        rate = misses / trials
        sigma = math.sqrt(bound * (1 - bound) / trials)
        self.assertLessEqual(rate, bound + 3 * sigma, f"miss rate {rate:.4f}, bound {bound:.4f}")
        self.assertGreater(misses, 0, "a small field should let some errors through")

    def test_a_passing_check_opens_uniform_values(self):
        """The padding makes the opened product uniform, whatever the inputs are."""
        field, trials = D.Ext(q=31, k=1, alpha=1), 3100
        counts = {inputs: [0] * 31 for inputs in (0, 5)}
        for inputs, hist in counts.items():
            for trial in range(trials):
                c = D.Committee(3, 1, field=field, seed=trial * 2 + inputs)
                for _ in range(6):
                    c.mul(c.share(inputs), c.share(inputs))
                x, y, z = c.verify(m=2)["opened"]
                self.assertEqual(field.mul(x, y), z)
                hist[x[0]] += 1
        for inputs, hist in counts.items():
            expected = trials / 31
            chi2 = sum((h - expected) ** 2 / expected for h in hist)
            self.assertLess(chi2, 70, f"inputs {inputs}: chi2 {chi2:.1f} on 30 dof")


class CostModelTest(unittest.TestCase):
    def test_one_check_per_phase(self):
        """A check over phase a's 1.6 million products, with fan-in 8."""
        cost = D.cost_model(1_600_000, m=8)
        self.assertEqual(cost["levels"], 7)
        self.assertEqual(cost["rounds"], 17)
        self.assertLess(cost["miss_bound"], 2.0 ** -128)

    def test_model_counts_match(self):
        c = committee_with_products(37)
        c.verify(m=2)
        cost = D.cost_model(37, m=2)
        self.assertEqual(c.rounds, cost["rounds"])
        self.assertEqual(c.cost["dot"], cost["inner_products"])
        self.assertEqual(c.cost["coin"], cost["coins"])


class SecurityNoteTest(unittest.TestCase):
    """docs/cryptography/malicious-committee-security.md states the model's bounds."""

    NOTE = REPO / "docs" / "cryptography" / "malicious-committee-security.md"

    def text(self):
        return " ".join(self.NOTE.read_text().split())

    def test_stated_bounds_match_the_model(self):
        text = self.text()
        E = D.Q ** D.K

        def checked(products):
            # epsilon_prod + epsilon_8 for one product check: (3 + 5(m-1)L)/(|E| - m), m = 8.
            levels = D.cost_model(products, m=8)["levels"]
            return (3 + 35 * levels) / (E - 8)

        checks = ((113_600, "2^-130.26"), (371_712, "2^-130.04"), (2_155_968, "2^-129.85"),
                  (313_678, "2^-130.04"), (1_209_344, "2^-130.04"), (381, "2^-131.24"))
        for products, stated in checks:
            self.assertEqual(f"2^{math.log2(checked(products)):.2f}", stated, products)
            self.assertIn(stated, text)
        # Lemma 2 alone stays (1 + 2(m-1)L)/(|E| - m).
        self.assertEqual(D.cost_model(381, m=8)["miss_bound"], (1 + 14 * 3) / (E - 8))
        self.assertEqual(f"2^{math.log2(1 / E):.1f}", "2^-138.0")
        self.assertIn("2^-138", text)
        # One accepted attempt: six product checks and 19 opening checks at 2 * 2^-138 each.
        attempt = sum(checked(p) for p, _ in checks) + 19 * 2 / E
        self.assertEqual(f"2^{math.log2(attempt):.1f}", "2^-127.6")
        self.assertIn("**2^-127.6**", text)
        self.assertIn("about 2^-87.6", text)
        # The parity theta's largest check needs 8 levels, the others at most 7.
        self.assertEqual(D.cost_model(2 ** 21 - 1, m=8)["levels"], 7)
        self.assertEqual(D.cost_model(2_155_968, m=8)["levels"], 8)
        self.assertEqual(D.cost_model(2 ** 24 - 1, m=8)["levels"], 8)

    def test_note_keeps_its_boundary(self):
        text = self.text()
        self.assertIn("It has not had independent external cryptographic review", text)
        self.assertIn("The argument covers n = 2t + 1 only", text)
        self.assertIn("**Independent review.** None.", text)


if __name__ == "__main__":
    unittest.main()
