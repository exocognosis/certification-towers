"""Tests for the committee-signing prototype that run without MP-SPDZ.

* The static transcript audit: mpc/Programs/Source/mldsa65_sign_attempt.mpc
  may open only c~, the accept bit, z and h inside the accepted branch, the
  two masked openings of its bit decomposition, in the handover the key
  check's residual and (only after a zero residual) its range sums, and in
  dealerless key generation the public seed, the nibble validity bits and t. Test-only
  reveals must sit under `if DEBUG:`. Mutations must make the audit fail.
* The handover dealer model (handover.py): what the committee opens is a
  function of the dealers' deviation alone, and each corrupt scenario is
  rejected.
* The Python ML-DSA-65 reference: it signs and verifies, and, when the Rust
  reference CLI is built, matches it byte for byte.
* The exhaustive check of the Decompose formula used inside the MPC, and of the
  program's own adder and Decompose code on every input (numpy).
"""

import ast
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
PROGRAM = REPO / "mpc" / "Programs" / "Source" / "mldsa65_sign_attempt.mpc"
SCRIPTS = REPO / "scripts" / "committee_signing"
REFERENCE_CLI = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", REPO / "target")) / "debug" / "committee_signing_reference"
HAS_NUMPY = importlib.util.find_spec("numpy") is not None

sys.path.insert(0, str(SCRIPTS))
import handover as H  # noqa: E402
import mldsa65_ref as R  # noqa: E402

# Functions whose reveals are part of the protocol, and what they open.
ALLOWED_REVEAL_FUNCTIONS = {
    "random_masks",  # validity bits of fresh random masks
    "bit_decompose",  # value - mask
}


def audit(source):
    """Return a list of violations of the leakage rule."""
    tree = ast.parse(source)
    parents = {}
    for node in ast.walk(tree):
        for child in ast.iter_child_nodes(node):
            parents[child] = node

    def ancestors(node):
        while node in parents:
            node = parents[node]
            yield node

    def under_debug(node):
        for anc in ancestors(node):
            if isinstance(anc, ast.If) and isinstance(anc.test, ast.Name) and anc.test.id == "DEBUG":
                return True
        return False

    def enclosing_function(node):
        for anc in ancestors(node):
            if isinstance(anc, ast.FunctionDef):
                return anc
        return None

    def decorated_by_if(fn, condition):
        return any(isinstance(d, ast.Call) and getattr(d.func, "id", None) == "if_" and
                   ast.unparse(d.args[0]) == condition for d in fn.decorator_list)

    def phase_of(node):
        child = node
        for anc in ancestors(node):
            if isinstance(anc, ast.If) and isinstance(anc.test, ast.Compare):
                comparators = [c for c in anc.test.comparators if isinstance(c, ast.Constant)]
                if isinstance(anc.test.left, ast.Name) and anc.test.left.id == "PHASE" and comparators:
                    if child in anc.body:
                        return comparators[0].value
            child = anc
        return "b"  # the final else branch of the phase dispatch is phase b

    violations = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        func = node.func
        name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", None)
        if name not in ("reveal", "reveal_print", "reveal_to"):
            continue
        if under_debug(node):
            continue
        fn = enclosing_function(node)
        if fn is not None and fn.name in ALLOWED_REVEAL_FUNCTIONS:
            continue
        if fn is not None and fn.name == "reveal_print" and name == "reveal":
            continue  # the helper itself; its call sites are checked below
        line = ast.get_source_segment(source, node) or ""
        phase = phase_of(node)
        if name == "reveal_to":
            violations.append(f"line {node.lineno}: reveal_to is not allowed")
        elif phase == "a" and name == "reveal" and "ctilde_bits" in line:
            continue
        elif fn is not None and fn.name == "binary_to_arith" and name == "reveal" and \
                line == "(x ^ r2).reveal()":
            continue  # x xor r' for a fresh daBit (r, r'): c~ to arithmetic shares (theta = binary)
        elif fn is not None and fn.name == "arith_to_binary" and name == "reveal" and line in (
                "(b + r - 2 * b * r).reveal()", "((r2 & r2) ^ r2).reveal()"):
            continue  # b xor r for a fresh daBit (r, r'), and r'^2 + r' of its binary half
        elif phase == "a" and name == "reveal" and line in (
                "sint.get_input_from(0, size=512).reveal()",
                "sint.get_input_from(member, size=512).reveal()"):
            continue  # each member's own mu, public (it is derived from pk and the message)
        elif phase == "b" and name == "reveal" and line == "(no_failure * weight_ok * ct0_ok).reveal()":
            continue  # S = 1: the accept bit (S > 1 opens only first_accept_index)
        elif phase == "b" and name == "reveal" and line == "fresh.reveal()":
            continue  # the public one-shot flag of the stored mask (1 after phase a)
        elif phase == "b" and name == "reveal" and line in (
                "(ct_stored - ct_in).reveal()",
                "(ntt(c_mine + sint(0, size=N), 1) - c_hat).reveal()",
                "(t_stored - t0_in).reveal()",
                "(ct0_mine - ct0).reveal()"):
            continue  # challenge binding: differences of public values, zero when honest
        elif phase == "b" and name == "reveal" and line == "first_accept_index.reveal()":
            continue  # S > 1: the batch index of the first accepted attempt (0: none), i.e. kappa
        elif phase == "coin" and name == "reveal" and line == "sint.get_random_bit(size=256).reveal()":
            continue  # the public seed rho
        elif phase == "keygen" and name == "reveal" and line == "(1 - above_eight).reveal()":
            continue  # validity of fresh random nibbles
        elif phase == "keygen" and name == "reveal" and line == "t_shares.reveal()":
            continue  # t = A s1 + s2, the public key with t0
        elif phase == "handover" and name == "reveal" and \
                line.startswith('(mat_vec(public["a_hat"], s1_hat) + s2 - t)'):
            continue  # the residual, a function of the dealers' deviations
        elif phase == "handover" and name == "reveal" and line == "s.reveal()" and \
                fn is not None and decorated_by_if(fn, "nonzero[0] == 0"):
            continue  # range sums, opened only after a zero residual
        elif phase == "b" and name == "reveal_print" and fn is not None and \
                isinstance(node.args[0], ast.Constant) and node.args[0].value in ("z", "h") and \
                any(isinstance(d, ast.Call) and getattr(d.func, "id", None) == "if_" and
                    isinstance(d.args[0], ast.Name) and d.args[0].id == "accept"
                    for d in fn.decorator_list):
            continue
        else:
            violations.append(f"line {node.lineno} (phase {phase}): {line.strip()[:80]}")
    return violations


class TranscriptAuditTest(unittest.TestCase):
    def test_program_opens_only_allowlisted_values(self):
        self.assertEqual(audit(PROGRAM.read_text()), [])

    def test_phase_b_refuses_a_used_mask(self):
        source = PROGRAM.read_text()
        self.assertEqual(source.count('runtime_error_if(fresh.reveal() != 1, "the stored mask was already used by a phase b")'), 2)
        self.assertEqual(source.count("sint.write_to_file(sint(0), position=POS_FRESH)"), 2)
        self.assertIn("sint.write_to_file(sint(1), position=POS_FRESH)", source)

    def test_phase_a_persists_only_after_its_checked_openings(self):
        """y, w, c~ and the flag are written after phase a's last opening (whose check() covers
        every product before it), behind a break_point, so an aborted phase a stores nothing
        that a later phase b could use."""
        source = PROGRAM.read_text()
        a = source[source.index('elif PHASE == "a":'):source.index("elif S == 1:")]
        last_open = a.rindex("revealed.assign(ctilde_bits.reveal())")
        fence = a.index("break_point()")
        writes = [a.index(w) for w in ("sint.write_to_file(y, position=POS_Y)",
                                       "sint.write_to_file(w, position=POS_W)",
                                       "sint.write_to_file(ctilde_s[s], position=POS_CT + 384 * s)",
                                       "sint.write_to_file(sint(1), position=POS_FRESH)")]
        self.assertLess(last_open, fence)
        self.assertTrue(all(fence < w for w in writes), writes)
        self.assertEqual(a.count("write_to_file"), 4)

    def test_members_outputs_must_agree(self):
        import run_committee_signing as RCS
        RCS.require_agreement("p", ["ctilde_byte 1\n"] * 3)
        with self.assertRaises(RuntimeError):
            RCS.require_agreement("p", ["ctilde_byte 1\n", "ctilde_byte 2\n", "ctilde_byte 1\n"])

    def test_phase_b_binds_the_challenge(self):
        source = PROGRAM.read_text()
        for message in ("phase b was given another c~ than phase a computed",
                        "phase b was given a challenge that is not SampleInBall(c~)",
                        "phase b was given a t0 that does not match the stored t",
                        "phase b was given a c t0 that does not match c and t0"):
            self.assertIn(message, source)
        self.assertNotIn("ct0_ok = public_input()", source)

    def test_clear_sample_in_ball_matches_the_reference(self):
        """The phase b recomputation, run as plain Python with the same 16-bit limb layout."""
        import hashlib
        import os
        src = PROGRAM.read_text()

        class FakeReg(int):
            pass

        ns = {"regint": int, "Q": R.Q}
        exec(src[src.index("ROUND_CONSTANTS = ("):src.index("RATE_BITS =")], ns)
        helpers = src[src.index("LIMB = 16"):src.index("STREAM_BYTES = ")]
        exec(helpers, ns)
        for _ in range(20):
            ct = os.urandom(48)
            bits = [(byte >> b) & 1 for byte in ct for b in range(8)]
            lanes = [[0] * 4 for _ in range(25)]
            for k in range(6):
                for limb in range(4):
                    lanes[k][limb] = sum(bits[64 * k + 16 * limb + z] << z for z in range(16))
            lanes[6][0] ^= 0x1F
            lanes[16][3] ^= 0x8000
            stream = []
            for _ in range(4):
                lanes = ns["clear_keccak_f"](lanes)
                stream += [(lanes[k // 8][(k % 8) // 2] >> (8 * (k % 2))) & 0xFF for k in range(136)]
            self.assertEqual(bytes(stream), hashlib.shake_256(ct).digest(544))

    def test_parallel_revealing_every_accept_bit_is_caught(self):
        # S > 1 must open only the first accepted index: the accept bits of the
        # attempts after it stay hidden (custody-trees cor:batch)
        source = PROGRAM.read_text()
        line = "    ok = no_failure * weight_ok * ct0_oks.get_vector()  # per attempt, secret\n"
        mutated = source.replace(line, line +
                                 "    print_ln('oks %s', (no_failure * weight_ok * ct0_oks.get_vector()).reveal())\n")
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_binary_mode_revealing_a_daBit_half_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("    c = (b + r - 2 * b * r).reveal()\n",
                                 "    c = (b + r - 2 * b * r).reveal()\n    print_ln(\"x %s\", r.reveal())\n", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_binary_mode_revealing_w1_bits_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("        w1_b = arith_to_binary(concat(w1_bits_s)).bit_decompose(6144 * S)\n",
                                 "        w1_b = arith_to_binary(concat(w1_bits_s)).bit_decompose(6144 * S)\n"
                                 "        print_ln(\"x %s\", w1_b[0].reveal())\n", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_binary_mode_binds_the_stored_ctilde(self):
        """theta = binary stores arithmetic shares of c~ and phase b checks them (no skip)."""
        source = PROGRAM.read_text()
        self.assertIn("ct_arith = binary_to_arith(", source)
        self.assertNotIn('if THETA != "binary":\n        _, (ct_stored,)', source)

    def test_binary_mode_revealing_ctilde_before_conversion_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("        ctilde_s = [ct_arith.get_vector(384 * s, 384) for s in range(S)]\n",
                                 "        ctilde_s = [ct_arith.get_vector(384 * s, 384) for s in range(S)]\n"
                                 "        print_ln(\"x %s\", digests[0][0].reveal())\n", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_binary_mode_has_the_daBit_arithmetic_bit_check(self):
        self.assertIn('runtime_error_if(n_nonbit[0] != 0, "daBit arithmetic half is not a bit")',
                      PROGRAM.read_text())

    def test_revealing_w1_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace(
            "    sint.write_to_file(y, position=POS_Y)",
            "    reveal_print(\"leak\", r1_bits[0])\n    sint.write_to_file(y, position=POS_Y)", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_revealing_z_outside_the_accepted_branch_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("    print_ln(\"accept %s\", accept)",
                                 "    print_ln(\"accept %s\", accept)\n    reveal_print(\"z\", z)", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_revealing_the_dealt_key_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("    s1_hat = ntt(s1, L)\n",
                                 "    s1_hat = ntt(s1, L)\n    reveal_print(\"leak\", s2)\n", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_range_sums_opened_regardless_of_the_residual_are_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("    accept = cint.Array(1)\n",
                                 "    print_ln(\"x %s\", sums[0].reveal())\n    accept = cint.Array(1)\n", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_revealing_the_generated_key_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("    s1_hat = ntt(s1, L)\n    t_shares =",
                                 "    s1_hat = ntt(s1, L)\n    reveal_print(\"leak\", s1)\n    t_shares =", 1)
        self.assertNotEqual(source, mutated)
        self.assertTrue(audit(mutated))

    def test_orchestrator_never_sums_shares(self):
        text = (SCRIPTS / "run_committee_signing.py").read_text()
        self.assertNotIn("Binary-Output", text)

    def test_orchestrator_reads_debug_reveals_only_in_debug_mode(self):
        source = (SCRIPTS / "run_committee_signing.py").read_text()
        tree = ast.parse(source)
        parents = {child: node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}

        def in_debug_block(node):
            while node in parents:
                node = parents[node]
                if isinstance(node, ast.If) and ast.unparse(node.test) == "args.debug":
                    return True
            return False

        labels = [n for n in ast.walk(tree)
                  if isinstance(n, ast.Constant) and isinstance(n.value, str)
                  and n.value.startswith("debug_") and not n.value.startswith("debug_w_")]
        reads = [n for n in labels if isinstance(parents.get(n), ast.Call)]
        self.assertTrue(reads, "expected the debug replay to read debug reveals")
        for node in reads:
            self.assertTrue(in_debug_block(node), f"line {node.lineno} reads {node.value} outside debug mode")


class BatchTamperInputsTest(unittest.TestCase):
    """The S > 1 coordinator-tamper hook changes only the target attempt's inputs (and t0, which
    the batch shares), each change consistent with itself so that only the binding check for
    that input can catch it in the MPC."""

    def test_only_the_target_attempt_changes(self):
        import run_committee_signing as RCS
        key = R.keygen_from_seed(bytes(32))
        c_tildes = [bytes([i]) * R.CTILDE_BYTES for i in (1, 2)]
        t0_len = len(RCS.flatten(key["t0"]))
        honest = RCS.tamper_batch_public(None, key, c_tildes, 1)
        seg = (len(honest) - t0_len) // 2
        for kind in RCS.TAMPER:
            with self.subTest(kind):
                bad = RCS.tamper_batch_public(kind, key, c_tildes, 1)
                self.assertEqual(len(bad), len(honest))
                self.assertNotEqual(bad, honest)
                if kind == "t0":
                    self.assertNotEqual(bad[:t0_len], honest[:t0_len])
                else:
                    self.assertEqual(bad[:t0_len + seg], honest[:t0_len + seg])  # attempt 0 honest
                    self.assertNotEqual(bad[t0_len + seg:], honest[t0_len + seg:])


class ReplayPhaseBHookTest(unittest.TestCase):
    """--test-replay-phase-b makes the coordinator run phase b twice with the same public inputs
    (the live run then checks that the MPC's one-shot flag refuses the second)."""

    def test_replay_runs_phase_b_twice_on_the_same_inputs(self):
        import types
        import run_committee_signing as RCS
        key = R.keygen_from_seed(bytes(32))
        c_tildes = [bytes([i + 1]) * R.CTILDE_BYTES for i in range(2)]
        for S in (1, 2):
            runs = []

            class Committee:
                parties = 3

                def run(self, phase, mode, inputs, public):
                    runs.append((phase, public))
                    if phase == "a":
                        if S == 1:
                            return "".join(f"ctilde_byte {b}\n" for b in c_tildes[0])
                        return "".join(f"ctilde_byte_{s} {b}\n" for s in range(S) for b in c_tildes[s])
                    return "accept 0\n" if S == 1 else "accept_index 0\n"

            args = types.SimpleNamespace(parallel=S, mode="random", max_attempts=S, debug=False,
                                         test_replay_phase_b=True, test_tamper_coordinator=None)
            with self.subTest(S=S), self.assertRaisesRegex(SystemExit, "was not refused"):
                if S == 1:
                    RCS.sign_message(Committee(), args, key, b"m", bytes(32), None)
                else:
                    RCS.sign_message_parallel(Committee(), args, key, b"m", bytes(32))
            b_runs = [pub for phase, pub in runs if phase == "b"]
            self.assertEqual(len(b_runs), 2)
            self.assertEqual(b_runs[0], b_runs[1])


class ReferenceTest(unittest.TestCase):
    def test_sign_and_verify(self):
        key = R.keygen_from_seed(bytes([9]) * 32)
        sig, _ = R.sign(key, b"reference", bytes([1]) * 32)
        self.assertEqual(len(sig), 3309)
        self.assertTrue(R.verify(key["public_key"], b"reference", sig))
        self.assertFalse(R.verify(key["public_key"], b"other message", sig))

    def test_public_key_from_t_matches_keygen(self):
        key = R.keygen_from_seed(bytes([3]) * 32)
        t = [(a + b) % R.Q for pa, pb in zip(R.mat_vec(key["a_hat"], key["s1"]), key["s2"])
             for a, b in zip(pa, pb)]
        derived = R.public_key_from_t(key["rho"], t)
        self.assertEqual(derived["public_key"], key["public_key"])
        self.assertEqual(derived["tr"], key["tr"])
        self.assertEqual(derived["t0"], key["t0"])

    @unittest.skipUnless(REFERENCE_CLI.exists(), "committee_signing_reference is not built")
    def test_matches_rust_byte_for_byte(self):
        seed, rnd, msg = bytes([5]) * 32, bytes([6]) * 32, b"cross-check"
        rust_key = json.loads(subprocess.check_output([str(REFERENCE_CLI), "keygen", "--seed", seed.hex()]))
        key = R.keygen_from_seed(seed)
        self.assertEqual(key["public_key"].hex(), rust_key["public_key"])
        rust_sig = json.loads(subprocess.check_output(
            [str(REFERENCE_CLI), "sign", "--seed", seed.hex(), "--message", msg.hex(), "--rnd", rnd.hex()]))
        self.assertEqual(R.sign(key, msg, rnd)[0].hex(), rust_sig["signature"])


class HandoverModelTest(unittest.TestCase):
    """The dealer model and the key check, simulated in the clear."""

    @classmethod
    def setUpClass(cls):
        cls.key = R.keygen_from_seed(bytes([2]) * 32)
        cls.secret = [c % R.Q for p in cls.key["s1"] + cls.key["s2"] for c in p]

    def committee_view(self, scenario, parties=4):
        points = [1, 2, 3]
        lambdas = H.lagrange_at_zero(points)
        dealings = H.shamir_share(self.secret, 5, 3)
        self.assertEqual(H.reconstruct(dealings, points, lambdas), self.secret)
        delta = H.deviation(scenario, self.key["a_hat"])
        e = [H.inv(lambdas[0]) * d % R.Q for d in delta]
        dealings[1] = [(v + x) % R.Q for v, x in zip(dealings[1], e)]
        members = H.reshare(dealings, points, lambdas, parties)
        dealt = [sum(col) % R.Q for col in zip(*members)]
        s1, s2 = H.split(dealt)
        a_s1 = [c for p in R.mat_vec(self.key["a_hat"], s1) for c in p]
        residual = [(a + b - t) % R.Q for a, b, t in zip(a_s1, [c for p in s2 for c in p], H.public_t(self.key))]
        return delta, dealt, residual

    def test_public_t_is_the_key_relation(self):
        a_s1 = [c for p in R.mat_vec(self.key["a_hat"], self.key["s1"]) for c in p]
        s2 = [c % R.Q for p in self.key["s2"] for c in p]
        self.assertEqual(H.public_t(self.key), [(a + b) % R.Q for a, b in zip(a_s1, s2)])

    def test_scenarios(self):
        for scenario in H.SCENARIOS:
            delta, dealt, residual = self.committee_view(scenario)
            self.assertEqual([(d - s) % R.Q for d, s in zip(dealt, self.secret)], delta, scenario)
            self.assertEqual(residual, H.predicted_residual(self.key["a_hat"], delta), scenario)
            accepts = not any(residual) and H.in_range(dealt)
            self.assertEqual(accepts, scenario == "honest", scenario)

    def test_shift_is_seen_the_same_way_for_every_key(self):
        other = R.keygen_from_seed(bytes([1]) * 32)
        self.assertEqual(R.centered(self.key["s2"][0][0]), R.ETA)
        self.assertLess(R.centered(other["s2"][0][0]), R.ETA)
        delta = H.deviation("shift", self.key["a_hat"])
        # What the committee opens does not depend on the key ...
        self.assertEqual(H.predicted_residual(self.key["a_hat"], delta),
                         H.predicted_residual(other["a_hat"], delta))
        # ... whereas a check with a secret t0 would have told the two keys apart.
        self.assertFalse(H.superseded_check_accepts(self.key, delta))
        self.assertTrue(H.superseded_check_accepts(other, delta))


ARTIFACT_RUNS = REPO / "artifacts" / "committee-signing-prototype" / "runs"
ARTIFACT_HANDOVER = REPO / "artifacts" / "committee-signing-prototype" / "handover"


class CommittedRunsTest(unittest.TestCase):
    """Every committed prototype signature verifies, and its transcript is minimal."""

    def reports(self):
        files = sorted(ARTIFACT_RUNS.glob("*.json"))
        self.assertTrue(files, "no committed prototype runs")
        return [json.loads(f.read_text()) for f in files]

    def test_signatures_verify(self):
        for r in self.reports():
            sig = bytes.fromhex(r["signature"])
            self.assertEqual(len(sig), 3309)
            self.assertTrue(R.verify(bytes.fromhex(r["public_key"]), r["message"].encode(), sig), r["message"])
            self.assertTrue(r["python_verify"] and r["rustcrypto_verify"])

    def test_transcript_holds_only_ctilde_and_accept_bits(self):
        for r in self.reports():
            accepted = [x for x in r["attempts"] if x["accept"]]
            self.assertEqual(len(accepted), 1)
            self.assertEqual(accepted[0], r["attempts"][-1])
            for x in r["attempts"]:
                self.assertTrue(set(x) <= {"attempt", "c_tilde", "accept",
                                           "c_tilde_matches_reference", "accept_matches_reference"})
            self.assertEqual(bytes.fromhex(r["signature"])[:48].hex(), accepted[0]["c_tilde"])

    def test_dealerless_runs(self):
        runs = [r for r in self.reports() if "keygen" in r]
        self.assertTrue(runs, "no committed dealerless run")
        for r in runs:
            self.assertEqual(r["keygen"]["key_setup"], "dealerless")
            # The public key's seed is the one the committee opened.
            self.assertEqual(r["public_key"][:64], r["keygen"]["rho"])
            self.assertEqual(r["mode"], "random")
            self.assertNotIn("handover", r)

    def test_audit_runs_match_the_reference(self):
        audits = [r for r in self.reports() if r["mode"] == "audit"]
        self.assertTrue(audits)
        for r in audits:
            self.assertTrue(r["signature_matches_reference"])
            self.assertTrue(all(x["c_tilde_matches_reference"] for x in r["attempts"]))


ARTIFACT_ROUNDS = REPO / "artifacts" / "committee-signing-prototype" / "round-reduction"


class RoundReductionRunsTest(unittest.TestCase):
    """The round reduction changed the cost of an attempt, not its result."""

    def test_same_attempts_fewer_rounds(self):
        steps = ("before", "adders-only", "after", "phase-b-merged")
        runs = {name: json.loads((ARTIFACT_ROUNDS / f"{name}-audit-n3.json").read_text())
                for name in steps}
        rounds = {}
        for name, r in runs.items():
            self.assertTrue(r["signature_matches_reference"] and r["rustcrypto_verify"], name)
            self.assertEqual([x["c_tilde"] for x in r["attempts"]],
                             [x["c_tilde"] for x in runs["before"]["attempts"]], name)
            self.assertEqual(r["signature"], runs["before"]["signature"], name)
            rounds[name] = sum(m["rounds"] for m in r["measurements"] if m["phase"] in ("a", "b"))
        for earlier, later in zip(steps, steps[1:]):
            self.assertLess(rounds[later], rounds[earlier], later)


ARTIFACT_MALICIOUS = REPO / "artifacts" / "committee-signing-prototype" / "malicious"
INJECTION_SCENARIOS = {"square", "validity", "opening", "adder", "keccak", "phase-b", "keygen", "handover"}


class MaliciousRunsTest(unittest.TestCase):
    """Runs of malicious-atlas-party: it signs, and every injected deviation aborts in time."""

    def test_audit_signatures_match_fips_204(self):
        files = sorted(ARTIFACT_MALICIOUS.glob("audit-*.json"))
        self.assertTrue(files, "no committed malicious-protocol signature")
        for f in files:
            r = json.loads(f.read_text())
            self.assertEqual(r["protocol"], "malicious-atlas-party.x", f.name)
            self.assertTrue(r["signature_matches_reference"] and r["rustcrypto_verify"], f.name)
            sig = bytes.fromhex(r["signature"])
            self.assertTrue(R.verify(bytes.fromhex(r["public_key"]), r["message"].encode(), sig))

    def test_every_injected_deviation_aborts_before_the_protected_opening(self):
        files = sorted(ARTIFACT_MALICIOUS.glob("injection-*.json"))
        self.assertTrue(files, "no committed injection runs")
        for f in files:
            report = json.loads(f.read_text())
            self.assertEqual(report["protocol"], "malicious-atlas-party-test.x")
            self.assertEqual({x["scenario"] for x in report["runs"]}, INJECTION_SCENARIOS, f.name)
            for x in report["runs"]:
                self.assertTrue(x["aborted"] and x["as_expected"], x["scenario"])
                self.assertFalse(x["opened"]["ctilde"] and x["must_abort_before"] in ("V0", "V1"))
                self.assertFalse(x["opened"]["accept"])
                self.assertFalse(x["opened"].get("keygen_t") or x["opened"].get("range_sums"))
                expected = {"opening": {"inconsistent sharing", "opening check failed",
                                        "square root of a non-square"},
                            "square": {"product check failed", "square root of a non-square"},
                            "keygen": {"product check failed", "square root of a non-square"}}
                self.assertIn(x["reason"], expected.get(x["scenario"], {"product check failed"}),
                              x["scenario"])


    def test_dealerless_signatures(self):
        files = sorted(ARTIFACT_MALICIOUS.glob("dealerless-*.json"))
        self.assertTrue(files, "no committed malicious-protocol dealerless run")
        for f in files:
            r = json.loads(f.read_text())
            self.assertEqual(r["protocol"], "malicious-atlas-party.x", f.name)
            self.assertEqual(r["keygen"]["key_setup"], "dealerless")
            self.assertEqual(r["public_key"][:64], r["keygen"]["rho"])
            sig = bytes.fromhex(r["signature"])
            self.assertTrue(R.verify(bytes.fromhex(r["public_key"]), r["message"].encode(), sig))
            self.assertTrue(r["python_verify"] and r["rustcrypto_verify"])

    def test_handover_decisions(self):
        files = sorted((ARTIFACT_MALICIOUS / "handover").glob("*.json"))
        self.assertEqual({f.name.split("-n")[0] for f in files},
                         {"honest-audit", "offset", "shift", "consistent"})
        for f in files:
            r = json.loads(f.read_text())
            h = r["handover"]
            self.assertTrue(h["residual_matches_prediction"], f.name)
            self.assertEqual(h["accepted"], h["expected_accept"], f.name)
            self.assertEqual(h["accepted"], f.name.startswith("honest"), f.name)
            if h["accepted"]:
                self.assertEqual(r["protocol"], "malicious-atlas-party.x")
                self.assertTrue(r["signature_matches_reference"] and r["rustcrypto_verify"], f.name)
            else:
                self.assertTrue(r["handover_outcome_as_expected"], f.name)


class KeccakThetaRunsTest(unittest.TestCase):
    """The parity theta changes the cost of an attempt, not its result."""

    def test_both_thetas_sign_the_same(self):
        folder = REPO / "artifacts" / "committee-signing-prototype" / "keccak-theta"
        for protocol in ("semi-honest", "malicious"):
            runs = {theta: json.loads((folder / f"{protocol}-{theta}-audit-n3.json").read_text())
                    for theta in ("xor", "parity")}
            for r in runs.values():
                self.assertTrue(r["signature_matches_reference"] and r["rustcrypto_verify"])
            self.assertEqual(runs["xor"]["signature"], runs["parity"]["signature"])
            self.assertEqual([x["c_tilde"] for x in runs["xor"]["attempts"]],
                             [x["c_tilde"] for x in runs["parity"]["attempts"]])
            rounds = {k: sum(m["rounds"] for m in r["measurements"] if m["phase"] == "a")
                      for k, r in runs.items()}
            self.assertLess(rounds["parity"], rounds["xor"], protocol)


class CommittedHandoverRunsTest(unittest.TestCase):
    """The committed MPC handover runs behaved as the key check requires."""

    def reports(self):
        files = sorted(ARTIFACT_HANDOVER.glob("*.json"))
        self.assertTrue(files, "no committed handover runs")
        return {f.stem: json.loads(f.read_text()) for f in files}

    def test_every_handover_decided_as_expected(self):
        for name, r in self.reports().items():
            h = r["handover"]
            self.assertTrue(r["handover_outcome_as_expected"], name)
            self.assertEqual(h["accepted"], h["scenario"] == "honest", name)
            self.assertTrue(h["residual_matches_prediction"], name)
            if h["residual_nonzero"]:
                self.assertEqual(h["range_sums_opened"], 0, name)  # nothing more is opened

    def test_the_shift_looks_the_same_for_both_keys(self):
        reports = self.reports()
        k1, k2 = reports["shift-n15-key1"]["handover"], reports["shift-n15-key2"]["handover"]
        self.assertNotEqual(reports["shift-n15-key1"]["public_key"], reports["shift-n15-key2"]["public_key"])
        self.assertEqual((k1["residual_support"], k1["residual_values"]), ([0], [1]))
        self.assertEqual((k1["residual_support"], k1["residual_values"]),
                         (k2["residual_support"], k2["residual_values"]))
        self.assertNotEqual(k1["oracle_superseded_check_accepts"], k2["oracle_superseded_check_accepts"])

    def test_signing_after_a_handover(self):
        runs = [json.loads(f.read_text()) for f in sorted(ARTIFACT_RUNS.glob("*handover*.json"))]
        self.assertTrue(runs, "no committed signing run after a handover")
        for r in runs:
            self.assertTrue(r["handover"]["accepted"])
            self.assertTrue(r["python_verify"] and r["rustcrypto_verify"])
        self.assertTrue(any(r["mode"] == "audit" and r["signature_matches_reference"] for r in runs))


@unittest.skipUnless(HAS_NUMPY, "needs numpy")
class DecomposeFormulaTest(unittest.TestCase):
    def test_formula_matches_fips_204_for_every_input(self):
        out = subprocess.run([sys.executable, str(SCRIPTS / "check_decompose_formula.py")],
                             capture_output=True, text=True, timeout=600)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn("formula matches FIPS 204 for all 8,380,417 values", out.stdout)
        self.assertIn("decompose and low_bits_ok match FIPS 204 for all 8,380,417 values", out.stdout)

    def test_a_broken_carry_is_caught(self):
        source = PROGRAM.read_text()
        mutated = source.replace("e = pre[-1][0] + pre[-1][1]", "e = pre[-1][0]", 1)
        self.assertNotEqual(source, mutated)
        with tempfile.NamedTemporaryFile("w", suffix=".mpc") as copy:
            copy.write(mutated)
            copy.flush()
            out = subprocess.run([sys.executable, str(SCRIPTS / "check_decompose_formula.py"), copy.name],
                                 capture_output=True, text=True, timeout=600)
        self.assertNotEqual(out.returncode, 0)
        self.assertIn("circuit", out.stderr)



@unittest.skipUnless(HAS_NUMPY, "needs numpy")
class CircuitPiecesTest(unittest.TestCase):
    """P8: the program's own SHAKE256, norm check, MakeHint, nibble rejection and mask map,
    run in the clear (check_circuit_pieces.py)."""

    def run_check(self, program=None):
        argv = [sys.executable, str(SCRIPTS / "check_circuit_pieces.py")] + ([program] if program else [])
        return subprocess.run(argv, capture_output=True, text=True, timeout=900)

    def test_the_pieces_match_fips_204(self):
        out = self.run_check()
        self.assertEqual(out.returncode, 0, out.stderr)
        for line in ("SHAKE256 (theta=parity)", "SHAKE256 (theta=xor)", "norm check", "MakeHint", "nibble"):
            self.assertIn(line, out.stdout)

    def test_a_wrong_rotation_or_a_changed_hint_is_caught(self):
        source = PROGRAM.read_text()
        for old, new, where in (("(0, 36, 3, 41, 18)", "(0, 37, 3, 41, 18)", "SHAKE256"),
                                ("(1 - d[2]) * (1 - d[3])", "(1 - d[2])", "no longer has")):
            mutated = source.replace(old, new, 1)
            self.assertNotEqual(source, mutated)
            with self.subTest(where), tempfile.NamedTemporaryFile("w", suffix=".mpc") as copy:
                copy.write(mutated)
                copy.flush()
                out = self.run_check(copy.name)
                self.assertNotEqual(out.returncode, 0)
                self.assertIn(where, out.stderr)

if __name__ == "__main__":
    unittest.main()
