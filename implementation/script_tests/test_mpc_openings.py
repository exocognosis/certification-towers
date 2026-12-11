"""G5: every opening in the signing program is one that the paper's simulation allows.

Theorem `rej` (rejected attempts are simulatable) holds only if, besides c~, the accept bit and
(z, h) of the accepted attempt, the program opens nothing but values covered by Lemma
`otheropen`: the public mu, public values and differences that are zero for honest parties,
validity bits of fresh random candidates, one-time-padded values, and the index of the first
accepted attempt. Until now that held "by inspection". This test pins it:

* every reveal outside `if DEBUG:` must match an entry of ALLOWED, with its category;
* every ALLOWED entry must still exist (no stale allowances);
* the outputs (z, h) are revealed only inside an `@if_(accept)` block;
* the member daemon compiles every phase with mode `random` and DEBUG `0`, since DEBUG
  reveals the key (s1, s2), w and z of rejected attempts, and audit mode fixes the masks.
"""

import pathlib
import re
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
SOURCE = REPO / "mpc" / "Programs" / "Source" / "mldsa65_sign_attempt.mpc"
MEMBER = REPO / "scripts" / "committee_signing" / "member.py"

# snippet (whitespace-normalized, matched as a substring of the line) -> Lemma `otheropen` category
ALLOWED = {
    "valid.assign(floatingpoint.BITLT(candidates, util.bit_decompose(Q, 23), 23).reveal())":
        "validity bits of fresh random candidates",
    "c = (value - b).reveal(False)": "one-time-padded value (fresh mask b, BitDecFull)",
    "c = (b + r - 2 * b * r).reveal()": "one-time-padded bit (fresh daBit r)",
    "bad = ((r2 & r2) ^ r2).reveal().to_regint_by_bit()": "zero for honest parties (daBit consistency)",
    "d = cint((x ^ r2).reveal().to_regint_by_bit())": "one-time-padded bit (fresh daBit r2)",
    "t1_scaled.assign((t_stored - t0_in).reveal())": "public value (t is public)",
    "runtime_error_if(count_nonzero((ct_stored - ct_in).reveal(), 384) != 0,":
        "difference zero for an honest coordinator (stored c~)",
    "runtime_error_if(count_nonzero((ntt(c_mine + sint(0, size=N), 1) - c_hat).reveal(), N) != 0,":
        "difference zero for an honest coordinator (challenge)",
    "runtime_error_if(count_nonzero((ct0_mine - ct0).reveal(), K * N) != 0,":
        "difference zero for an honest coordinator (c t0)",
    'print_ln("coin_bits %s", sint.get_random_bit(size=256).reveal())': "public coin (seed rho)",
    "valid.assign((1 - above_eight).reveal())": "validity bits of fresh random candidates",
    'print_ln("keygen_t %s", t_shares.reveal())': "public key t",
    "residual = (mat_vec(public[\"a_hat\"], s1_hat) + s2 - t).reveal()":
        "key-check residual, a function of dealer deviations only (Prop. keycheck)",
    "opened = [s.reveal() for s in sums]": "key-check range sums, opened only when the residual is 0",
    "mu_arr.assign(sint.get_input_from(0, size=512).reveal())": "public mu",
    "other.assign(sint.get_input_from(member, size=512).reveal())": "public mu (equality check)",
    "revealed.assign(ctilde_bits.reveal())": "c~ of the attempt",
    'runtime_error_if(fresh.reveal() != 1, "the stored mask was already used by a phase b")':
        "one-shot flag, zero-knowledge for honest coordinator (public control bit)",
    "accept = (no_failure * weight_ok * ct0_ok).reveal()": "accept bit",
    "accept = first_accept_index.reveal()": "index of the first accepted attempt",
}
# (z, h) of the accepted attempt: allowed only inside @if_(accept)
OUTPUT_CALLS = ('reveal_print("z",', 'reveal_print("h",')
REVEAL = re.compile(r"\.reveal\(|reveal_to\(|reveal_print\(")


def norm(s):
    return " ".join(s.split())


def scan(text):
    """Yield (lineno, line, under_debug, under_accept) for every reveal call line."""
    stack = []  # (indent, kind)
    for no, raw in enumerate(text.splitlines(), 1):
        if not raw.strip() or raw.strip().startswith("#"):
            continue
        indent = len(raw) - len(raw.lstrip())
        stripped = raw.strip()
        if stack and stack[-1] == (indent, "decorator") and stripped.startswith("def "):
            stack[-1] = (indent, "accept")  # the decorated body is the accept block
            continue
        while stack and indent <= stack[-1][0]:
            stack.pop()
        if REVEAL.search(stripped) and not stripped.startswith("def "):
            kinds = {k for _, k in stack}
            yield no, stripped, "debug" in kinds, "accept" in kinds
        if stripped.startswith("if DEBUG"):
            stack.append((indent, "debug"))
        elif stripped.startswith("@if_(accept)"):
            stack.append((indent, "decorator"))
        elif stripped.endswith(":"):
            stack.append((indent, "block"))


class OpeningsTest(unittest.TestCase):
    def setUp(self):
        self.text = SOURCE.read_text()
        self.found = list(scan(self.text))

    def test_every_production_opening_is_allowed(self):
        bad = []
        for no, line, debug, accept in self.found:
            if debug or line.startswith("print_ln(label"):  # the reveal_print helper body
                continue
            if line.startswith(OUTPUT_CALLS):
                if not accept:
                    bad.append(f"{no}: output outside @if_(accept): {line}")
                continue
            if not any(norm(snippet) in norm(line) for snippet in ALLOWED):
                bad.append(f"{no}: {line}")
        self.assertEqual(bad, [], "openings not covered by Lemma otheropen; classify or remove them")

    def test_no_stale_allowance(self):
        lines = [norm(line) for _, line, debug, _ in self.found if not debug]
        stale = [s for s in ALLOWED if not any(norm(s) in line for line in lines)]
        self.assertEqual(stale, [])

    def test_outputs_exist_only_under_accept(self):
        outs = [(no, accept) for no, line, debug, accept in self.found if not debug and line.startswith(OUTPUT_CALLS)]
        self.assertGreaterEqual(len(outs), 4)  # z and h, for S = 1 and for batches
        self.assertTrue(all(accept for _, accept in outs), outs)

    def test_debug_reveals_secrets_so_it_must_stay_gated(self):
        debug = [line for _, line, d, _ in self.found if d]
        self.assertTrue(any("debug_s1" in line for line in debug))
        for _, line, d, _ in self.found:
            if "debug_" in line:
                self.assertTrue(d, f"debug reveal outside `if DEBUG:`: {line}")

    def test_member_compiles_random_mode_without_debug(self):
        member = MEMBER.read_text()
        self.assertIn('str(self.n), "random", "0", *theta_args]', member)
        self.assertIn('def name(self, phase, mode="random"):', member)
        self.assertNotIn('"audit"', member)
        self.assertNotRegex(member, r'self\.name\([^)]*mode\s*=')


if __name__ == "__main__":
    unittest.main()
