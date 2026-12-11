"""The evidence test matrix: sizes, tiers, what each cell runs and what its verdict needs.

Shared by run_cell.py (runs a cell) and verdict.py (decides it from the files alone).
docs/evidence/METHODOLOGY.md describes the same matrix in prose; keep the two in step.
"""
import hashlib

SIZES = [63, 95, 127, 191, 255]
TIERS = ["correctness", "scale", "adversarial", "churn"]

SEMI_HONEST = "atlas-party.x"
MALICIOUS = "malicious-atlas-party.x"
BINCHK = "malicious-atlas-party-binchk.x"
BINCHK_TEST = "malicious-atlas-party-binchk-test.x"
SEMI_HONEST_BINARY_MAX_N = 128  # GF(2^8) extraction matrix: 2n <= 256 points

# The adversarial catalogue every adversarial cell must contain (scripts/desktop/adversarial.py).
CATALOGUE = (["handover-offset", "handover-shift", "handover-consistent", "custody-stale-share",
              "equivocation"]
             + [f"coordinator-{k}" for k in ("ctilde", "challenge", "t0", "ct0", "binary-ctilde")]
             + [f"inject-{k}" for k in ("square", "validity", "adder", "keccak", "phase-b", "opening",
                                        "keygen", "handover")]
             + [f"inject-{k}" for k in ("bin-and", "bin-open", "bin-ctilde", "dabit-flip", "dabit-x", "dabit-flip-ctilde")])

CUSTODY_SHAPE = "9,5,3"
CHURN_EPOCHS = 3
CHURN_PER_EPOCH = 2


def cell_name(n, tier):
    return f"n{n}-{tier}"


def churn_seeds(n):
    """Fixed key and churn seeds per n, so a rerun deals the same key and replaces the same validators."""
    key = hashlib.sha256(f"latagg evidence key n={n}".encode()).hexdigest()
    churn = hashlib.sha256(f"latagg evidence churn n={n}".encode()).hexdigest()
    return key, churn


def sweep_runs(n, tier):
    """(theta, protocols) for the correctness and scale tiers: one sweep.py call each."""
    parity = [SEMI_HONEST, MALICIOUS]
    binary = ([SEMI_HONEST] if n <= SEMI_HONEST_BINARY_MAX_N else []) + [BINCHK]
    return [("parity", parity), ("binary", binary)]


def sweep_keys(n, tier):
    """The results.jsonl keys a correctness or scale cell must have succeeded on (sweep.row_key)."""
    mode = "audit" if tier == "correctness" else "random"
    keys = []
    for theta, protocols in sweep_runs(n, tier):
        for p in protocols:
            name = p.replace("-party", "").removesuffix(".x")
            keys.append(f"n{n}-{name}-{mode}" + ("-binary" if theta == "binary" else ""))
    return keys
