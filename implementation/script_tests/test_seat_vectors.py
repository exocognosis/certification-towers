"""G6: the member daemon (Python floor_seats) and the Rust checkpoint tool (Rust pos::seats::floor_apportion)
apportion seats identically. Both check the same committed vectors, tests/vectors/seats.json;
tests/pos_seat_vectors.rs is the Rust side. Regenerate with: python3 script_tests/test_seat_vectors.py --write
"""

import json
import pathlib
import random
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "committee_signing"))
import member as M  # noqa: E402

VECTORS = ROOT / "tests" / "vectors" / "seats.json"


def cases():
    rng = random.Random(20261209)
    out = [([1, 1, 1, 1], 63), ([1] * 20, 63), ([1] * 84, 255), ([5, 3, 1, 1], 31),
           ([2**62, 1, 1, 7], 64), ([10**12, 3 * 10**11, 7, 1, 1], 100)]
    for _ in range(40):
        n = rng.randint(1, 40)
        powers = [rng.choice([rng.randint(1, 100), rng.randint(1, 10**9), rng.randint(1, 2**60)]) for _ in range(n)]
        seats = rng.randint(3 * n + 1, 3 * n + 200)
        out.append((powers, seats))
    return out


def compute():
    return [{"stakes": p, "total_seats": s, "seats": [len(parties) for parties in M.floor_seats(p, s)],
             "guard_holds": s > 3 * len(p)} for p, s in cases()]


class SeatVectorTest(unittest.TestCase):
    def test_python_floor_seats_matches_the_committed_vectors(self):
        self.assertEqual(json.loads(VECTORS.read_text()), compute())

    def test_every_vector_meets_the_guard(self):
        self.assertTrue(all(v["guard_holds"] for v in compute()))


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        VECTORS.write_text(json.dumps(compute(), indent=1) + "\n")
    else:
        unittest.main()
