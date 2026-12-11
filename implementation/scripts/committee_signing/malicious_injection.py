#!/usr/bin/env python3
"""Error-injection runs of the malicious-secure committee (malicious-atlas-party).

One party deviates, through the test build malicious-atlas-party-test.x:

  square     adds an error to the first product of phase a, a squaring that
             makes a random bit; if r^2 + e is not a square, the bit
             generation itself aborts, before the check (this depends only on
             r^2, not on the bit)
  validity   adds an error to the last product before the mask validity bits
             are opened (inside the comparison with q)
  adder      adds an error to a product of the HighBits adders of phase a
  keccak     adds an error to a product inside SHAKE256
  phase-b    adds an error to a product of phase b, after its validity check
  opening    sends a wrong share in the first opening of phase a
  keygen     adds an error to a product of dealerless key generation, which
             must abort before the nibble validity bits and t are opened
  handover   adds an error to a product of the handover's range check, which
             must abort before the range sums are opened (the residual, linear
             in the inputs, is opened before any product)

Binary circuit (--theta binary --protocol malicious-atlas-party-binchk-test.x):

  bin-and     adds an error to an AND of the binary SHAKE256 (chi)
  bin-open    sends a wrong share in the program's daBit bitness test r'^2 + r'
              (its first binary opening)
  bin-ctilde  sends a wrong share in the opening of the first bit of c~; the
              check right after the binary opening must abort before c~ is printed
  dabit-flip  contributes a different bit to the binary half of one daBit than
              to its arithmetic half (both halves bits, but different); the daBit
              consistency check must abort
  dabit-x     contributes the field element X to the binary half of one daBit (a
              non-bit); the binary product check of the bitness claims must abort
  dabit-flip-ctilde
              as dabit-flip, for a daBit that converts c~ back to arithmetic shares
              (number 6,149: after the 6,144 of w1, S = 1); a flipped bit would store
              another c~ for phase b's binding check, so the daBit check must abort

Each run deals a key, stores it (phase key, honest), runs phase a, and phase
b when the scenario targets it, and records where the committee aborted. A
run passes if the honest parties abort before the value the check protects
is opened: the mask validity bits (V0), c~ (V1) or the accept bit (V2).

Usage:
  malicious_injection.py --mpspdz DIR [--parties N] [--port P] [--report PATH]
      [--protocol X --theta binary] SCENARIO...
"""
import argparse
import json
import pathlib
import re
import sys
import types

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mldsa65_ref as R  # noqa: E402
import run_committee_signing as S  # noqa: E402

PROTOCOL = "malicious-atlas-party-test.x"
CORRUPT = 1

# Where each error goes, as a function of the products each check covers, which
# an honest calibration run measures first ("sizes": phase -> list of product
# counts, one per check, in order). In phase a the first check (V0) covers the
# squarings for the mask bits, then the comparison of the candidates with q; the
# second (V1) covers the decomposition tails, the HighBits adders and SHAKE256,
# whose products come last.
SCENARIOS = {
    "square": {"phase": "a", "product": lambda s: 0, "before": "V0"},
    "validity": {"phase": "a", "product": lambda s: s["a"][0] - 1, "before": "V0"},
    "adder": {"phase": "a", "product": lambda s: s["a"][0] + 300000, "before": "V1"},
    "keccak": {"phase": "a", "product": lambda s: s["a"][0] + s["a"][1] - 50000, "before": "V1"},
    "phase-b": {"phase": "b", "product": lambda s: s["b"][0] + 100000, "before": "V2"},
    "opening": {"phase": "a", "opening": 0, "before": "V0"},
    "keygen": {"phase": "keygen", "product": lambda s: s["keygen"][0] - 600, "before": "K0"},
    "handover": {"phase": "handover", "product": lambda s: s["handover"][0] * 2 // 3, "before": "H1"},
    # binary circuit: "a_bin" lists the binary product checks of phase a (the last
    # one, before c~, covers SHAKE256's ANDs), "a_bin_open" the binary opening checks
    "bin-and": {"phase": "a", "binary": True, "before": "V1",
                "bin_product": lambda s: sum(s["a_bin"][:-1]) + s["a_bin"][-1] // 2},
    "bin-open": {"phase": "a", "binary": True, "before": "V1",
                 "bin_opening": lambda s: sum(s["a_bin_open"][:-2])},
    "bin-ctilde": {"phase": "a", "binary": True, "before": "V1",
                   "bin_opening": lambda s: sum(s["a_bin_open"][:-1])},
    "dabit-flip": {"phase": "a", "binary": True, "before": "V1", "dabit": "5"},
    "dabit-x": {"phase": "a", "binary": True, "before": "V1", "dabit": "5:x"},
    "dabit-flip-ctilde": {"phase": "a", "binary": True, "before": "V1", "dabit": "6149"},
}


def injection(spec, sizes):
    if "bin_product" in spec:
        return {"DZK_INJECT_BIN": f"{CORRUPT}:{spec['bin_product'](sizes)}:1"}
    if "bin_opening" in spec:
        return {"DZK_INJECT_OPEN_BIN": f"{CORRUPT}:{spec['bin_opening'](sizes)}"}
    if "dabit" in spec:
        return {"DZK_INJECT_DABIT": f"{CORRUPT}:{spec['dabit']}"}
    if "opening" in spec:
        return {"DZK_INJECT_OPEN": f"{CORRUPT}:{spec['opening']}"}
    return {"DZK_INJECT": f"{CORRUPT}:{spec['product'](sizes)}:1"}


def check_sizes(committee):
    return [int(n) for n in re.findall(r"^DZK check \d+: (\d+) products", committee.last_errors[0], re.M)]


def binary_check_sizes(committee):
    """Products of each binary product check, and values of each binary opening check."""
    log = committee.last_errors[0]
    return ([int(n) for n in re.findall(r"^DZK binary check \d+: (\d+) products", log, re.M)],
            [int(n) for n in re.findall(r"^DZK binary opening check: (\d+) values", log, re.M)])


DETECTED = ("product check failed", "opening check failed", "inconsistent sharing")
DABIT = ("daBit check failed",)
# A wrong value inside random-bit generation can make the opened r^2 + e a non-square;
# MP-SPDZ then aborts on its square root before the check runs and before the value is
# used. That happens with probability about 1/2. In "opening", the first opening of phase a
# is such a square, so a wrong share there hits the same abort.
EXPECTED_REASONS = {name: DETECTED + ("square root of a non-square",)
                    for name in ("square", "opening", "keygen")}
EXPECTED_REASONS["dabit-flip"] = DABIT
EXPECTED_REASONS["dabit-flip-ctilde"] = DABIT


def opened(outputs):
    """Which protected values any party printed."""
    text = "".join(outputs)
    # A value counts as opened when it is printed. In binary mode the label of the first
    # c~ byte is printed before its reveal instruction runs, so the label alone is not
    # an opening.
    return {"ctilde": bool(re.search(r"ctilde_byte(_\d+)? -?\d+", text)), "accept": bool(re.search(r"^accept ", text, re.M)),
            "keygen_t": "keygen_t" in text, "range_sums": "handover_range_sum" in text}


def run_other_phase(committee, key, dealt, name, spec, inject):
    """keygen or handover with the injection; True if the phase aborted."""
    committee.env.update(inject)
    try:
        if spec["phase"] == "keygen":
            committee.run("keygen", "random", {}, [])
        else:
            args = types.SimpleNamespace(parties=committee.parties, handover="honest",
                                         dealers=5, dealer_threshold=3)
            S.run_handover(committee, args, dealt, key)
        return False
    except RuntimeError:
        return True
    finally:
        for k in inject:
            committee.env.pop(k, None)
        committee.scrub()


def calibrate(committee, key, dealt, mu_bits, phases):
    """Honest runs of the phases; the product count of each check, in order."""
    sizes = {}
    shares1 = S.additive_shares(S.flatten(dealt["s1"]), committee.parties)
    shares2 = S.additive_shares(S.flatten(dealt["s2"]), committee.parties)
    try:
        if {"a", "b"} & phases:
            committee.run("key", "random", {p: shares1[p] + shares2[p] for p in range(committee.parties)}, [])
            out_a = committee.run("a", "audit", audit_inputs(committee, key, mu_bits), [])
            sizes["a"] = check_sizes(committee)
            sizes["a_bin"], sizes["a_bin_open"] = binary_check_sizes(committee)
            committee.run(*phase_b_inputs(key, out_a))
            sizes["b"] = check_sizes(committee)
        if "keygen" in phases:
            committee.run("keygen", "random", {}, [])
            sizes["keygen"] = check_sizes(committee)
        if "handover" in phases:
            args = types.SimpleNamespace(parties=committee.parties, handover="honest",
                                         dealers=5, dealer_threshold=3)
            S.run_handover(committee, args, dealt, key)
            sizes["handover"] = check_sizes(committee)
    finally:
        committee.scrub()
    print(json.dumps({"calibration": sizes}), flush=True)
    return sizes


def audit_inputs(committee, key, mu_bits):
    """Phase a inputs: party 0's audit mask, then every member's own mu (all honest here)."""
    y = R.expand_mask(R.shake256(key["k_seed"] + bytes(32) + R.message_representative(key["tr"], b"x"), 64), 0)
    return S.phase_a_inputs(committee.parties, S.flatten(y), [mu_bits] * committee.parties)


def phase_b_inputs(key, out_a):
    c_tilde = bytes(int(v) % 256 for v in re.findall(r"^ctilde_byte (-?\d+)", out_a, re.M))
    c_hat = R.ntt(R.sample_in_ball(c_tilde))
    ct0 = [R.poly_mul(c_hat, p) for p in key["t0"]]
    return ("b", "random", {}, S.phase_b_public(key, c_tilde, c_hat, ct0))


def run_scenario(committee, key, dealt, name, mu_bits, sizes):
    spec = SCENARIOS[name]
    inject = injection(spec, sizes)
    if spec["phase"] in ("keygen", "handover"):
        record = {"scenario": name, "corrupt_party": CORRUPT, "injection": inject,
                  "must_abort_before": spec["before"],
                  "aborted": run_other_phase(committee, key, dealt, name, spec, inject)}
        return finish(record, committee, name, spec)
    shares1 = S.additive_shares(S.flatten(dealt["s1"]), committee.parties)
    shares2 = S.additive_shares(S.flatten(dealt["s2"]), committee.parties)
    committee.run("key", "random", {p: shares1[p] + shares2[p] for p in range(committee.parties)}, [])
    a_inputs = audit_inputs(committee, key, mu_bits)
    record = {"scenario": name, "corrupt_party": CORRUPT, "injection": inject,
              "must_abort_before": spec["before"]}
    try:
        if spec["phase"] == "b":
            phase_inputs = phase_b_inputs(key, committee.run("a", "audit", a_inputs, []))
        else:
            phase_inputs = ("a", "audit", a_inputs, [])
        committee.env.update(inject)
        try:
            committee.run(*phase_inputs)
            record["aborted"] = False
        except RuntimeError:
            record["aborted"] = True
        finally:
            for k in inject:
                committee.env.pop(k, None)
    finally:
        committee.scrub()
    return finish(record, committee, name, spec)


def finish(record, committee, name, spec):
    errors = "".join(committee.last_errors)
    record["opened"] = opened(committee.last_outputs)
    log = committee.last_errors[0]
    record["checks_passed"] = len(re.findall(r"^DZK check \d+: .* passed", log, re.M))
    record["opening_checks_passed"] = len(re.findall(r"^DZK opening check: .* passed", log, re.M))
    record["reason"] = ("product check failed" if "product check failed" in errors else
                        "opening check failed" if "opening check failed" in errors else
                        "inconsistent sharing" if "inconsistent Shamir" in errors else
                        "square root of a non-square" if "square root of non-square" in errors else
                        "daBit check failed" if "daBit check failed" in errors else
                        next((line.strip() for line in errors.splitlines() if "error" in line.lower()), None))
    protected = {"V0": None, "V1": "ctilde", "V2": "accept", "K0": "keygen_t", "H1": "range_sums"}[spec["before"]]
    record["as_expected"] = record["aborted"] and not (protected and record["opened"][protected]) and \
        record["reason"] in EXPECTED_REASONS.get(name, DETECTED)
    if spec["before"] in ("V0", "K0"):
        # The abort is at V0 itself: no opening was verified, so the validity bits
        # were not opened, and if the products at V0 passed, the openings failed.
        record["as_expected"] &= record["opening_checks_passed"] == 0 and (
            record["checks_passed"] == 0 or
            (record["checks_passed"] == 1 and record["reason"] in ("opening check failed", "inconsistent sharing")))
    print(json.dumps(record), flush=True)
    return record


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz", required=True)
    ap.add_argument("--parties", type=int, default=3)
    ap.add_argument("--port", type=int, default=41000)
    ap.add_argument("--report", default=None)
    ap.add_argument("--batch-size", type=int, default=S.DEFAULT_BATCH_SIZE)
    ap.add_argument("--protocol", default=PROTOCOL,
                    help="test build; malicious-atlas-party-binchk-test.x for the binary scenarios")
    ap.add_argument("--theta", choices=["parity", "xor", "binary"], default="parity")
    ap.add_argument("scenarios", nargs="+", choices=sorted(SCENARIOS))
    args = ap.parse_args()
    for s in args.scenarios:
        if SCENARIOS[s].get("binary") and args.theta != "binary":
            ap.error(f"scenario {s} needs --theta binary")
    seed = bytes(range(32))
    dealt = json.loads(S.sh([str(S.REFERENCE_CLI), "keygen", "--seed", seed.hex()]))
    key = R.keygen_from_seed(seed)
    committee = S.Committee(args.mpspdz, args.parties, args.protocol, False, args.port, args.batch_size,
                            theta=args.theta)
    committee.env["DZK_VERBOSE"] = "1"
    jobs = [("key", "random"), ("a", "audit"), ("b", "random")]
    jobs += [(SCENARIOS[s]["phase"], "random") for s in args.scenarios if SCENARIOS[s]["phase"] in ("keygen", "handover")]
    committee.compile(key["a_hat"], jobs)
    mu = R.message_representative(key["tr"], b"injection test")
    mu_bits = [(byte >> b) & 1 for byte in mu for b in range(8)]
    sizes = calibrate(committee, key, dealt, mu_bits, {SCENARIOS[s]["phase"] for s in args.scenarios})
    records = [run_scenario(committee, key, dealt, name, mu_bits, sizes) for name in args.scenarios]
    if args.report:
        pathlib.Path(args.report).write_text(json.dumps(
            {"parties": args.parties, "protocol": args.protocol, "theta": args.theta,
             "batch_size": args.batch_size,
             "calibration": sizes, "runs": records}, indent=1))
    sys.exit(0 if all(r["as_expected"] for r in records) else 1)


if __name__ == "__main__":
    main()
