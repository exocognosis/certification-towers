#!/usr/bin/env python3
"""Orchestrator for the committee-signing prototype (honest-majority MPC).

Runs one ML-DSA-65 signature inside an n-party MP-SPDZ committee:

  1. deal   A trusted dealer (the Rust `committee_signing_reference keygen`)
            generates the key. By default s1 and s2 are split into n additive
            shares, one input file per party, and phase `key` stores NTT(s1),
            NTT(s2) as secret shares in each party's persistence file.
            With --handover, the key is Shamir-shared to a set of dealers
            instead, t of them reshare it to the committee (handover.py), and
            phase `handover` checks the result against the public
            t = t1 * 2^d + t0 inside the MPC before storing it. A corrupt
            scenario makes one dealer deviate; the run then ends after the
            check, which must reject.
            With --dealerless there is no dealer: phase `coin` opens a public
            seed rho, and phase `keygen` samples s1 and s2 inside the MPC and
            opens only t = A s1 + s2, from which the orchestrator derives the
            public key (rho, t1), tr and the public t0.
  2. attempt, repeated until accepted:
     a      phase `a` samples y inside the MPC (or reads it in audit mode),
            computes w = A y, HighBits and c~ = SHAKE256(mu || w1Encode(w1)),
            and opens only c~;
            the orchestrator computes the public c = SampleInBall(c~) and c t0;
     b      phase `b` computes z, the checks and the hints, and opens only the
            accept bit, and z and h if accepted.
  3. The orchestrator packs (c~, z, h) and verifies the signature with the
     Python reference and with the independent RustCrypto verifier.

The orchestrator never receives y, w, w1, the low bits, or any value of a
rejected attempt. Without --dealerless, the dealer is trusted.

Usage:
  run_committee_signing.py --mpspdz DIR --parties N [--mode random|audit]
                           [--protocol atlas-party.x] [--seed HEX32]
                           [--message TEXT] [--rnd HEX32] [--debug]
                           [--handover honest|offset|shift|consistent]
                           [--dealers D] [--dealer-threshold T]
                           [--stop-after-handover] [--dealerless] [--report PATH]
                           [--port P] [--port-max P] [--reuse-compiled]
                           [--checkpoint JSON --certificate-out PATH]

With --checkpoint, the committee signs the canonical checkpoint message of
src/checkpoint.rs (built by `latagg-checkpoint message` once the epoch key is
known) instead of --message, and the run ends with a checkpoint certificate that
`latagg-checkpoint verify` accepts. The JSON file holds chain_id (text), epoch,
height, block_hash and validator_set_hash (32-byte hex).

With --rotation, the committee instead signs an epoch rotation to another key
(`latagg-checkpoint rotation-message`); the JSON file holds chain_id, from_epoch,
new_validator_set_hash and new_public_key (hex). --certificate-out then receives
the encoded rotation, which `latagg-checkpoint verify-chain` accepts with this
committee's public key as the genesis key.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import secrets
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))
import handover as H  # noqa: E402
import hosts as HOSTS  # noqa: E402
import mldsa65_ref as R  # noqa: E402

PROGRAM = "mldsa65_sign_attempt"
SOURCE = REPO / "mpc" / "Programs" / "Source" / f"{PROGRAM}.mpc"
TARGET_DIR = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", REPO / "target"))
REFERENCE_CLI = TARGET_DIR / "debug" / "committee_signing_reference"
CHECKPOINT_CLI = TARGET_DIR / "debug" / "latagg-checkpoint"
QC_COMETBFT = pathlib.Path(os.environ.get(
    "QC_COMETBFT", pathlib.Path.home() / "Developer" / "cometbft-bin" / "qc-cometbft"))
CHECKPOINT_FIELDS = ("chain_id", "epoch", "height", "block_hash", "validator_set_hash")
# MP-SPDZ preprocessing batch (-b). Its own default of 10,000 here costs about
# 600 more rounds per attempt (3,220 against 2,630 at n = 3, semi-honest) for
# the same traffic.
DEFAULT_BATCH_SIZE = 100000


def require_agreement(prog, outputs):
    """Every member prints what the program opens; refuse to use opened values unless all
    members report the same, so one corrupt member cannot substitute values."""
    if len(set(outputs)) != 1:
        differing = [p for p in range(len(outputs)) if outputs[p] != outputs[0]]
        raise RuntimeError(f"{prog}: members' outputs disagree (parties {differing[:10]} differ "
                           f"from party 0); refusing to use any opened value")


def sh(cmd, **kwargs):
    return subprocess.run(cmd, check=True, capture_output=True, text=True, **kwargs).stdout


def parse_vector(text, label):
    m = re.search(rf"^{label} \[([^\]]*)\]", text, re.M)
    if not m:
        raise RuntimeError(f"missing {label} in MPC output")
    return [int(v) % R.Q for v in m.group(1).split(",") if v.strip()]


def ml_dsa_cert(pem):
    """True if pem exists and holds an ML-DSA-65 key (OpenSSL 3.5+ to parse it)."""
    if not pem.exists():
        return False
    openssl = os.environ.get("LATAGG_OPENSSL") or next(
        (p for p in ("/opt/homebrew/opt/openssl@3/bin/openssl",) if os.path.exists(p)), "openssl")
    out = subprocess.run([openssl, "x509", "-in", str(pem), "-noout", "-text"],
                         capture_output=True, text=True)
    return out.returncode == 0 and "Public Key Algorithm: ML-DSA-65" in out.stdout


class Committee:
    IP_FILE = "Player-Data/committee-hosts"

    def __init__(self, mpspdz, parties, protocol, debug, port, batch_size=None, hosts=None,
                 theta="parity", port_max=None, reuse_compiled=False, parallel=1):
        self.root = pathlib.Path(mpspdz).resolve()
        self.parties = parties
        self.protocol = protocol
        self.debug = "1" if debug else "0"
        self.port = port
        # With port_max, the party ports wrap back to the first one instead of
        # growing past port_max (for example into the ephemeral port range).
        self.first_port = port
        self.port_max = port_max
        self.reuse_compiled = reuse_compiled
        self.env = {"DYLD_LIBRARY_PATH": f"{self.root}:{self.root}/local/lib",
                    "LD_LIBRARY_PATH": f"{self.root}:{self.root}/local/lib",
                    "PATH": "/usr/bin:/bin:/usr/sbin:/sbin"}
        # malicious-atlas-party: DZK_VERBOSE logs each check; DZK_INJECT* drive the test build
        self.env.update({k: v for k, v in os.environ.items() if k.startswith("DZK_")})
        self.measurements = []
        self.party_args = ["-b", str(batch_size)] if batch_size else []
        # every party prints what the program opens (MP-SPDZ's default is party 0 only), so
        # run() can require all members to report the same values
        self.party_args += ["-OF", "."]
        self.theta_args = [] if theta == "parity" else [theta]  # the program's default is parity
        # binary: phase a's SHAKE256 on binary shares, compiled with mixed circuits (-X).
        # A prototype: under malicious-atlas-party.x the binary circuit runs MP-SPDZ's own
        # malicious Shamir over GF(2^40) (MaliciousCcdSecret), not the overlay's check; see
        # docs/cryptography/binary-keccak.md.
        self.mixed = theta == "binary"
        if parallel > 1:  # S attempts per batch; the program reads S after theta
            self.theta_args = [theta, str(parallel)]
        # None: every party runs in self.root, on this machine. Otherwise each
        # party runs on its host (hosts.py), reached at the host's address.
        self.hosts = hosts
        self.host_of = {p: h for h in hosts for p in h.parties} if hosts else {}

    def name(self, phase, mode="random"):
        return "-".join([PROGRAM, phase, str(self.parties), mode, self.debug, *self.theta_args])

    def compile(self, a_hat, jobs):
        shutil.copy(SOURCE, self.root / "Programs" / "Source" / SOURCE.name)
        public = self.root / "Programs" / "Public-Input" / "mldsa65_committee_public.json"
        public.parent.mkdir(parents=True, exist_ok=True)
        if a_hat is not None:
            public.write_text(json.dumps({"a_hat": a_hat}))
        (self.root / "Persistence").mkdir(exist_ok=True)
        for phase, mode in jobs:
            t0 = time.time()
            mixed = ["-X"] if self.mixed and phase == "a" else []
            argv = [sys.executable, "compile.py", "-M", *mixed, "-P", str(R.Q), PROGRAM, phase,
                    str(self.parties), mode, self.debug, *self.theta_args]
            # The bytecode depends on the program, the public matrix and the arguments.
            stamp = hashlib.sha256(SOURCE.read_bytes() + (public.read_bytes() if public.exists() else b"")
                                   + " ".join(argv[2:]).encode()).hexdigest()
            stamp_file = self.root / "Programs" / "Schedules" / f"{self.name(phase, mode)}.stamp"
            if self.reuse_compiled and stamp_file.exists() and stamp_file.read_text() == stamp \
                    and (self.root / "Programs" / "Schedules" / f"{self.name(phase, mode)}.sch").exists():
                print(f"reusing compiled {self.name(phase, mode)}", flush=True)
                continue
            stamp_file.unlink(missing_ok=True)
            sh(argv, cwd=self.root)
            stamp_file.write_text(stamp)
            print(f"compiled {self.name(phase, mode)} in {time.time() - t0:.1f}s", flush=True)
        if not all(ml_dsa_cert(self.root / "Player-Data" / f"P{p}.pem") for p in range(self.parties)):
            # MP-SPDZ's TLS (patched) accepts only ML-DSA-65 certificates; older RSA ones are replaced
            sh(["Scripts/setup-ssl.sh", str(self.parties)], cwd=self.root)
        if self.hosts:
            self.distribute([self.name(phase, mode) for phase, mode in jobs])

    def distribute(self, progs):
        """Copy the compiled programs and the certificates to every host."""
        rels = []
        for prog in progs:
            rels.append(f"Programs/Schedules/{prog}.sch")
            rels += [str(f.relative_to(self.root))
                     for f in sorted((self.root / "Programs" / "Bytecode").glob(f"{prog}-*.bc"))]
        for host in self.hosts:
            host.push(self.root, rels)
            certs = [f"Player-Data/P{p}.pem" for p in range(self.parties)] + \
                [f"Player-Data/P{p}.key" for p in host.parties]
            if host.push(self.root, certs):
                host.rehash()

    def run(self, phase, mode, party_inputs, public_values):
        prog = self.name(phase, mode)
        self.port += self.parties + 16  # party i listens on port + i; never reuse a range
        if self.port_max is not None and self.port + self.parties > self.port_max:
            self.port = self.first_port  # that range was last used many runs ago
        t0 = time.time()
        if self.hosts:
            procs = self.launch_on_hosts(prog, party_inputs, public_values)
        else:
            data = self.root / "Player-Data"
            for p in range(self.parties):
                values = party_inputs.get(p, [])
                (data / f"Input-P{p}-0").write_text(" ".join(str(v) for v in values) + "\n")
            (self.root / "Programs" / "Public-Input" / prog).write_text(
                " ".join(str(v) for v in public_values) + "\n")
            procs = []
            for p in range(self.parties):
                cmd = [*HOSTS.Host(self.root).time_prefix(), f"./{self.protocol}", "-N", str(self.parties),
                       "-p", str(p), "-pn", str(self.port), "-h", "localhost", *self.party_args, prog]
                procs.append(subprocess.Popen(cmd, cwd=self.root, env=self.env, text=True,
                                              stdout=subprocess.PIPE, stderr=subprocess.PIPE))
        outs = [pr.communicate(timeout=6 * 3600) for pr in procs]
        wall = time.time() - t0
        codes = [pr.returncode for pr in procs]
        return self.collect(prog, phase, mode, outs, codes, wall)

    def collect(self, prog, phase, mode, outs, codes, wall):
        """Check every party's exit code and opened values, record the costs; party 0's stdout."""
        out0, err0 = outs[0]
        self.last_outputs = [out for out, _ in outs]
        self.last_errors = [err for _, err in outs]
        if "DZK_VERBOSE" in self.env:
            for line in err0.splitlines():
                if line.startswith("DZK "):
                    print(f"  {phase}: {line}", flush=True)
        if set(codes) != {0}:
            worst = min(range(self.parties), key=lambda i: codes[i])
            detail = "".join(line + "\n" for line in outs[worst][1].splitlines()
                             if not re.match(r"^\s+\d+\s", line))
            # runtime_error_if messages go to the party's stdout; keep them in the report
            said = "".join(line + "\n" for line in outs[worst][0].splitlines()[-5:])
            raise RuntimeError(f"{prog} failed with {codes}; party {worst}: {said}{detail[-1500:]}")
        require_agreement(prog, self.last_outputs)
        text = out0 + err0
        sent = re.search(r"Data sent = ([\d.e+]+) MB in ~(\d+) rounds", text)
        glob = re.search(r"Global data sent = ([\d.e+]+) MB", text)
        rss = [r for _, err in outs for r in [HOSTS.max_rss_mb(err)] if r is not None]
        # per-party CPU (user + system), in party order; None where /usr/bin/time printed nothing
        cpu = [HOSTS.cpu_seconds(err) for _, err in outs]
        known = [c for c in cpu if c is not None]
        self.measurements.append({
            "phase": phase, "mode": mode, "wall_s": round(wall, 1),
            "rounds": int(sent.group(2)) if sent else None,
            "per_party_mb": float(glob.group(1)) / self.parties if glob else None,
            "max_rss_mb": round(max(rss), 1) if rss else None,
            "cpu_s_party_mean": round(sum(known) / len(known), 2) if known else None,
            "cpu_s_party_max": round(max(known), 2) if known else None,
            "cpu_s_total": round(sum(known), 2) if known else None,
            "cpu_s_parties": [None if c is None else round(c, 2) for c in cpu],
        })
        return out0

    def launch_on_hosts(self, prog, party_inputs, public_values):
        """Write each run's files on the hosts, then start every party on its host."""
        addresses = "".join(f"{self.host_of[p].address}:{self.port + p}\n" for p in range(self.parties))
        for host in self.hosts:
            host.write_text(f"Programs/Public-Input/{prog}", " ".join(str(v) for v in public_values) + "\n")
            host.write_text(self.IP_FILE, addresses)
            for p in host.parties:
                host.write_text(f"Player-Data/Input-P{p}-0",
                                " ".join(str(v) for v in party_inputs.get(p, [])) + "\n")
        procs = []
        for p in range(self.parties):
            host = self.host_of[p]
            env = {**host.library_env(), **{k: v for k, v in self.env.items() if k.startswith("DZK_")}}
            cmd = host.time_prefix() + [f"./{self.protocol}", "-N", str(self.parties), "-p", str(p),
                                        "-ip", self.IP_FILE, *self.party_args, prog]
            procs.append(host.popen(cmd, env))
        return procs

    def scrub(self):
        if self.hosts:
            for host in self.hosts:
                host.scrub([f for p in host.parties for f in (
                    f"Player-Data/Input-P{p}-0", f"Persistence/Transactions-P{p}.data",
                    f"Persistence/Transactions-clear-P{p}.data", f"Persistence/Transactions-gf2n-P{p}.data")])
            return
        for p in range(self.parties):
            for path in [self.root / "Player-Data" / f"Input-P{p}-0",
                         self.root / "Persistence" / f"Transactions-P{p}.data",
                         self.root / "Persistence" / f"Transactions-clear-P{p}.data",
                         self.root / "Persistence" / f"Transactions-gf2n-P{p}.data"]:
                if path.exists():
                    path.write_bytes(b"\0" * path.stat().st_size)
                    path.unlink()


def phase_a_inputs(parties, audit_y, member_mu_bits):
    """Private inputs of phase a: party 0's audit mask (if any), then each member's own mu.

    Every member enters the 512 bits of the mu it derived itself; the program opens them
    and aborts unless all agree (see the phase a source)."""
    assert len(member_mu_bits) == parties
    inputs = {p: list(member_mu_bits[p]) for p in range(parties)}
    if audit_y is not None:
        inputs[0] = list(audit_y) + inputs[0]
    return inputs


def challenge_public(c_tilde, c_hat, ct0):
    """One attempt's public inputs to phase b: c~ as 384 bits (LSB first), c_hat = NTT(c), c t0."""
    return [(byte >> b) & 1 for byte in c_tilde for b in range(8)] + list(c_hat) + flatten(ct0)


def phase_b_public(key, c_tilde, c_hat, ct0):
    """Public inputs of phase b (S = 1): t0, then the attempt's c~, c_hat and c t0. Phase b checks
    each against what it stored or recomputes, and computes the bit [||c t0|| < gamma2]
    itself, so a dishonest coordinator can only make it abort."""
    return flatten(key["t0"]) + challenge_public(c_tilde, c_hat, ct0)


TAMPER = ("ctilde", "challenge", "t0", "ct0")


def tamper_phase_b(kind, key, c_tilde, c_hat, ct0):
    """Test only: a dishonest coordinator's phase b inputs (S = 1). Each changes one input
    and keeps the others consistent with it, so only the matching binding check can catch it:
    ctilde: another c~, with c_hat and c t0 derived from it (phase a's stored c~ differs);
    challenge: the honest c~ with c_hat of another c; t0: one t0 coefficient off by one;
    ct0: one c t0 coefficient off by one. Returns phase b's public inputs."""
    t0 = [list(p) for p in key["t0"]]
    if kind == "ctilde":
        c_tilde = bytes([c_tilde[0] ^ 1]) + c_tilde[1:]
        c_hat = R.ntt(R.sample_in_ball(c_tilde))
        ct0 = [R.poly_mul(c_hat, p) for p in t0]
    elif kind == "challenge":
        c_hat = R.ntt(R.sample_in_ball(bytes([c_tilde[0] ^ 1]) + c_tilde[1:]))
        ct0 = [R.poly_mul(c_hat, p) for p in t0]
    elif kind == "t0":
        t0[0][0] = (t0[0][0] + 1) % R.Q
        ct0 = [R.poly_mul(c_hat, p) for p in t0]
    elif kind == "ct0":
        ct0 = [list(p) for p in ct0]
        ct0[0][0] = (ct0[0][0] + 1) % R.Q
    return flatten(t0) + challenge_public(c_tilde, c_hat, ct0)


def tamper_batch_public(kind, key, c_tildes, target):
    """Test only: a dishonest coordinator's batched phase b inputs (S > 1). The S - 1 attempts
    other than `target` get honest inputs; attempt `target` gets the inputs tamper_phase_b gives
    for `kind`. t0 is shared by the batch, so the t0 case changes it for every attempt, with
    each c t0 recomputed from the changed t0. Returns phase b's public inputs."""
    t0 = [list(p) for p in key["t0"]]
    if kind == "t0":
        t0[0][0] = (t0[0][0] + 1) % R.Q
    public = flatten(t0)
    for s, c_tilde in enumerate(c_tildes):
        c_hat = R.ntt(R.sample_in_ball(c_tilde))
        ct0 = [R.poly_mul(c_hat, p) for p in t0]
        if s == target and kind != "t0":
            public += tamper_phase_b(kind, key, c_tilde, c_hat, ct0)[len(flatten(t0)):]
        else:
            public += challenge_public(c_tilde, c_hat, ct0)
    return public


def replay_phase_b(committee, args, public_b):
    """Test only (--test-replay-phase-b): the coordinator runs phase b a second time on the same
    phase a, with the same public inputs. Phase a's one-shot flag must make it abort before
    anything is opened, or z would be opened twice for one mask y."""
    if getattr(args, "test_replay_phase_b", False):
        committee.run("b", "random", {}, public_b)
        raise SystemExit("a second phase b on one phase a was not refused")


def mu_bits_of(tr, message):
    mu = R.message_representative(tr, message)
    return [(byte >> b) & 1 for byte in mu for b in range(8)]


def additive_shares(vector, parties):
    shares = [[secrets.randbelow(R.Q) for _ in vector] for _ in range(parties - 1)]
    last = [(v - sum(col)) % R.Q for v, col in zip(vector, zip(*shares))] if shares else list(vector)
    return shares + [last]


def flatten(polys):
    return [c % R.Q for poly in polys for c in poly]


def run_handover(committee, args, dealt, key):
    """Deal to dealers, reshare to the committee, and run the in-MPC key check."""
    points = list(range(1, args.dealer_threshold + 1))  # a minimal authorized set
    lambdas = H.lagrange_at_zero(points)
    secret = flatten(dealt["s1"]) + flatten(dealt["s2"])
    dealings = H.shamir_share(secret, args.dealers, args.dealer_threshold)
    assert H.reconstruct(dealings, points, lambdas) == secret, "dealer sharing broken"
    delta = H.deviation(args.handover, key["a_hat"])
    corrupt = points[0]
    e = [H.inv(lambdas[0]) * d % R.Q for d in delta]  # the corrupt dealer's own offset
    dealings[corrupt] = [(v + x) % R.Q for v, x in zip(dealings[corrupt], e)]
    del secret
    members = H.reshare(dealings, points, lambdas, args.parties)
    del dealings
    out = committee.run("handover", "random", {p: members[p] for p in range(args.parties)},
                        H.public_t(key))
    del members
    residual = parse_vector(out, "handover_residual")
    sums = [int(v) % R.Q for v in re.findall(r"^handover_range_sum (-?\d+)", out, re.M)]
    accepted = int(re.search(r"^handover_accept (-?\d+)", out, re.M).group(1)) == 1
    nonzero = [i for i, v in enumerate(residual) if v]
    record = {
        "scenario": args.handover, "dealers": args.dealers,
        "dealer_threshold": args.dealer_threshold, "corrupt_dealer": None if args.handover == "honest" else corrupt,
        "residual_nonzero": len(nonzero),
        "residual_matches_prediction": residual == H.predicted_residual(key["a_hat"], delta),
        "range_sums_opened": len(sums),
        "range_sums_nonzero": sum(1 for v in sums if v),
        "accepted": accepted,
        "expected_accept": not any(delta),
    }
    if args.handover == "shift":
        # The shift moves coefficient 0 of s2 by +1. Its residual is that unit
        # vector, whatever s2 is; the trusted dealer (test oracle) also records
        # what a check with a secret t0 would have opened for this key.
        record["residual_support"] = nonzero
        record["residual_values"] = [residual[i] for i in nonzero]
        record["oracle_superseded_check_accepts"] = H.superseded_check_accepts(key, delta)
    print(f"handover ({args.handover}): accepted={accepted} residual_nonzero={len(nonzero)} "
          f"range_sums={len(sums)}", flush=True)
    return record


def finish_handover(report, committee, args, key):
    report["measurements"] = committee.measurements
    report["public_key"] = key["public_key"].hex()
    h = report["handover"]
    ok = h["accepted"] == h["expected_accept"] and h["residual_matches_prediction"]
    report["handover_outcome_as_expected"] = ok
    print(json.dumps({"handover": h, "as_expected": ok}))
    if args.report:
        pathlib.Path(args.report).write_text(json.dumps(report, indent=1))
    sys.exit(0 if ok else 1)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz", default=None, help="MP-SPDZ directory (not with --members)")
    ap.add_argument("--parties", type=int, required=True)
    ap.add_argument("--mode", choices=["random", "audit"], default="random")
    ap.add_argument("--protocol", default="atlas-party.x")
    ap.add_argument("--seed", default=None)
    ap.add_argument("--message", default="checkpoint 1")
    ap.add_argument("--rnd", default=None)
    ap.add_argument("--max-attempts", type=int, default=40)
    ap.add_argument("--debug", action="store_true")
    ap.add_argument("--port", type=int, default=24000)
    ap.add_argument("--reuse-compiled", action="store_true",
                    help="skip a compile whose program, public matrix and arguments are unchanged")
    ap.add_argument("--port-max", type=int, default=None,
                    help="keep the party ports below this; wrap back to --port instead of passing it")
    ap.add_argument("--parallel", type=int, default=1,
                    help="attempts per batch S (a power of 2); 1 is sequential signing")
    ap.add_argument("--theta", choices=["parity", "xor", "binary"], default="parity",
                    help="Keccak theta: one parity polynomial (6 rounds per Keccak round, the "
                         "default) or XOR layers (7 rounds, a third of the products); binary "
                         "runs phase a's SHAKE256 on binary shares (prototype; see "
                         "docs/cryptography/binary-keccak.md)")
    ap.add_argument("--hosts", default=None,
                    help="JSON hosts file placing the parties on hosts (see hosts.py); default: all here")
    ap.add_argument("--batch-size", type=int, default=DEFAULT_BATCH_SIZE,
                    help=f"MP-SPDZ preprocessing batch size (-b); default {DEFAULT_BATCH_SIZE}, 0 for MP-SPDZ's")
    ap.add_argument("--report", default=None)
    ap.add_argument("--handover", choices=H.SCENARIOS, default=None)
    ap.add_argument("--dealers", type=int, default=5)
    ap.add_argument("--dealer-threshold", type=int, default=3)
    ap.add_argument("--stop-after-handover", action="store_true")
    ap.add_argument("--checkpoint", default=None,
                    help="sign this checkpoint (JSON) and emit a checkpoint certificate")
    ap.add_argument("--rotation", default=None,
                    help="sign this epoch rotation (JSON) and emit the encoded rotation")
    ap.add_argument("--certificate-out", default=None)
    ap.add_argument("--service-dir", default=None,
                    help="serve one epoch from this directory (see epoch_service)")
    ap.add_argument("--chain-id", default=None, help="chain id for --service-dir")
    ap.add_argument("--epoch", type=int, default=None, help="epoch number for --service-dir")
    ap.add_argument("--certified-wait-s", type=float, default=60.0,
                    help="dytallix: how long to wait for every member's node to show a submitted "
                         "checkpoint's epoch certified (reported as certified, not part of ok)")
    ap.add_argument("--service-idle-timeout", type=float, default=7200.0,
                    help="end an idle service after this many seconds, keeping the key shares "
                         "(default one 2 h Towers epoch)")
    ap.add_argument("--phase-timeout", type=float, default=3600.0,
                    help="with --members: seconds one MPC phase may run before members kill "
                         "their parties (the try then counts as aborted)")
    ap.add_argument("--request-retries", type=int, default=2,
                    help="in --service-dir: retries of a request whose MPC aborted, before it is "
                         "recorded as failed and the service moves on (default 2)")
    ap.add_argument("--validator-set", default=None,
                    help="the epoch's validator set (JSON) for --service-dir")
    ap.add_argument("--finality", choices=["mldsa-votes", "cometbft", "dytallix"], default="mldsa-votes",
                    help="how members check finality in --service-dir (dytallix: members derive "
                         "the message from their own nodes and submit the certificate themselves)")
    ap.add_argument("--validator-set-hash", default=None,
                    help="the epoch's CometBFT validators_hash (hex), with --finality cometbft")
    ap.add_argument("--member-rpc", default=None,
                    help="comma-separated CometBFT RPC endpoints, one per member")
    ap.add_argument("--test-equivocate-member", type=int, default=None,
                    help="test only: this member derives a different message; the MPC must abort")
    ap.add_argument("--test-replay-phase-b", action="store_true",
                    help="test only: the coordinator runs phase b twice on one phase a; the MPC "
                         "must abort the second")
    ap.add_argument("--test-tamper-coordinator", choices=TAMPER, default=None,
                    help="test only: the coordinator gives phase b a wrong input; the MPC must abort")
    ap.add_argument("--dealerless", action="store_true",
                    help="generate the key inside the MPC (phases coin and keygen); no dealer")
    ap.add_argument("--certificate-version", type=int, choices=[1, 2], default=1,
                    help="2: checkpoint certificates carry the root of the validators' votes "
                         "(needs --members and mldsa-votes finality); rotations are unchanged")
    ap.add_argument("--members", default=None,
                    help="members file (see members.py): each member runs its own seats and "
                         "derives its own inputs; this process only schedules. Needs "
                         "--service-dir; the key is always generated dealerlessly")
    ap.add_argument("--seats-height", type=int, default=None,
                    help="dytallix finality: the tower boundary height whose validator set fixes the "
                         "committee's seats (members check it on their own nodes; P2-R66)")
    args = ap.parse_args()
    if args.members:
        if not args.service_dir or args.hosts or args.mode != "random" \
                or args.debug or args.handover or args.test_equivocate_member is not None \
                or args.test_tamper_coordinator or args.test_replay_phase_b:
            ap.error("--members runs an epoch service (--service-dir) in random mode, "
                     "without --hosts, --debug, --handover or coordinator-side test hooks")
        args.dealerless = True
    elif args.mpspdz is None:
        ap.error("--mpspdz is required")
    if args.certificate_version == 2 and (not args.members or args.finality != "mldsa-votes"):
        ap.error("--certificate-version 2 needs --members and --finality mldsa-votes")
    if args.finality == "dytallix" and not (args.members and args.service_dir):
        ap.error("--finality dytallix needs --members and --service-dir (members certify; P2-SIG)")
    if (args.finality == "dytallix") != (args.seats_height is not None) or (args.seats_height or 0) < 0:
        ap.error("--seats-height H (H >= 0) goes with --finality dytallix, and only with it")
    if args.parallel < 1 or args.parallel & (args.parallel - 1):
        ap.error("--parallel must be a power of 2")
    if args.parallel > 1 and (args.debug or (args.service_dir and not args.members)):
        # members: S is the members' own setting (members_dev.py setup --parallel)
        ap.error("--parallel excludes --debug, and --service-dir without --members")
    if args.checkpoint and args.rotation:
        ap.error("--checkpoint and --rotation are exclusive")
    if args.service_dir and (args.checkpoint or args.rotation or args.stop_after_handover):
        ap.error("--service-dir excludes --checkpoint, --rotation and --stop-after-handover")
    if args.service_dir and (args.chain_id is None or args.epoch is None):
        ap.error("--service-dir needs --chain-id and --epoch")
    if args.service_dir and args.finality == "mldsa-votes" and args.validator_set is None:
        ap.error("--finality mldsa-votes needs --validator-set")
    if args.finality == "cometbft":
        if args.validator_set_hash is None or args.member_rpc is None:
            ap.error("--finality cometbft needs --validator-set-hash and --member-rpc")
        args.member_rpc = args.member_rpc.split(",")
        if len(args.member_rpc) != args.parties:
            ap.error("--member-rpc needs one endpoint per member")
    if args.dealerless and (args.handover or args.mode != "random"):
        ap.error("--dealerless runs random mode without --handover")
    if args.handover not in (None, "honest"):
        args.stop_after_handover = True  # a corrupt handover must abort

    seed = bytes.fromhex(args.seed) if args.seed else secrets.token_bytes(32)
    rnd = bytes.fromhex(args.rnd) if args.rnd else secrets.token_bytes(32)
    message = args.message.encode()

    if args.members:
        import members as MEMBERS  # the coordinator side of member.py
        committee = MEMBERS.MemberCommittee(args.members, args.parties, args.epoch, args.port,
                                            args.port_max, args.phase_timeout, args.seats_height)
        key, keygen_record = committee.dealerless_keygen()
        if args.parallel not in (1, committee.parallel):
            raise SystemExit(f"--parallel {args.parallel}, but the members run S = {committee.parallel}")
        args.parallel = committee.parallel  # S is what the members compiled
        keygen_record["parallel"] = args.parallel
        args.protocol = committee.protocol  # what the members run, for the report
        return epoch_service(committee, args, key, rnd, None, keygen_record)
    hosts = HOSTS.load(args.hosts, args.parties) if args.hosts else None
    committee = Committee(args.mpspdz, args.parties, args.protocol, args.debug, args.port,
                          args.batch_size, hosts, args.theta, args.port_max, args.reuse_compiled,
                          args.parallel)
    if args.dealerless:
        try:
            key, keygen_record = dealerless_keygen(committee, args)
        except BaseException:
            committee.scrub()
            raise
        if args.debug:
            committee.scrub()
            print(json.dumps(keygen_record))
            if args.report:
                pathlib.Path(args.report).write_text(json.dumps(keygen_record, indent=1))
            sys.exit(0 if keygen_record["debug_ok"] else 1)
        if args.service_dir:
            return epoch_service(committee, args, key, rnd, None, keygen_record)
        return sign_and_report(committee, args, key, message, rnd, None, keygen_record)

    # 1. deal (trusted dealer, as the Rust reference) and cross-check the Python reference
    dealt = json.loads(sh([str(REFERENCE_CLI), "keygen", "--seed", seed.hex()]))
    key = R.keygen_from_seed(seed)
    assert key["public_key"].hex() == dealt["public_key"], "Python and Rust keys differ"
    jobs = [("handover" if args.handover else "key", "random")]
    if not args.stop_after_handover:
        jobs += [("b", "random"), ("a", args.mode)]
    committee.compile(key["a_hat"], jobs)
    if args.service_dir:
        return epoch_service(committee, args, key, rnd, dealt, None)
    return sign_and_report(committee, args, key, message, rnd, dealt, None)


def dealerless_keygen(committee, args):
    """Phases coin and keygen: the committee generates the key; no party holds it."""
    committee.compile(None, [("coin", "random")])
    bits = parse_vector(committee.run("coin", "random", {}, []), "coin_bits")
    rho = bytes(sum(bits[8 * i + j] << j for j in range(8)) for i in range(32))
    a_hat = R.expand_a(rho)
    committee.compile(a_hat, [("keygen", "random")] + ([] if args.debug else [("b", "random"), ("a", "random")]))
    out = committee.run("keygen", "random", {}, [])
    t = parse_vector(out, "keygen_t")
    key = R.public_key_from_t(rho, t)
    record = {"key_setup": "dealerless", "rho": rho.hex()}
    print(f"keygen: rho={rho.hex()[:16]}... public key {len(key['public_key'])} bytes", flush=True)
    if args.debug:
        # Test-only: check the sampled key against the opened t and FIPS 204's ranges.
        s1 = parse_vector(out, "debug_s1")
        s2 = parse_vector(out, "debug_s2")
        s1_polys = [s1[R.N * i:R.N * (i + 1)] for i in range(R.L)]
        a_s1 = [c for p in R.mat_vec(a_hat, s1_polys) for c in p]
        coeffs = [R.centered(c) for c in s1 + s2]
        record["debug_t_matches"] = t == [(a + b) % R.Q for a, b in zip(a_s1, s2)]
        record["debug_in_range"] = all(abs(c) <= R.ETA for c in coeffs)
        record["debug_histogram"] = {v: coeffs.count(v) for v in range(-R.ETA, R.ETA + 1)}
        record["debug_ok"] = record["debug_t_matches"] and record["debug_in_range"]
    return key, record


def setup_key(committee, args, key, dealt, keygen_record, report):
    """Store the signing key in the committee: dealt, handed over, or already generated."""
    if keygen_record:
        return  # phase keygen already stored NTT(s1), NTT(s2)
    if args.handover:
        report["handover"] = run_handover(committee, args, dealt, key)
        if args.stop_after_handover:
            return
        if not report["handover"]["accepted"]:
            raise SystemExit("the honest handover was rejected")
        return
    s1_shares = additive_shares(flatten(dealt["s1"]), args.parties)
    s2_shares = additive_shares(flatten(dealt["s2"]), args.parties)
    committee.run("key", "random",
                  {p: s1_shares[p] + s2_shares[p] for p in range(args.parties)}, [])
    del s1_shares, s2_shares


def sign_message(committee, args, key, message, rnd, dealt, member_messages=None):
    """Run signing attempts on `message` until one is accepted.

    The key stays stored in the committee (phases a and b read it from the
    persistence files), so this can be called again for the next message.
    `member_messages[p]` is the message member p derived and checked on its own
    (default: `message` for every member); the MPC aborts unless all agree.
    Returns (signature or None, attempt records).
    """
    mu = R.message_representative(key["tr"], message)
    member_messages = member_messages or [message] * committee.parties
    member_mu_bits = [mu_bits_of(key["tr"], m) for m in member_messages]
    attempts = []
    rho_pp = R.shake256(key["k_seed"] + rnd + mu, 64) if args.mode == "audit" else None
    for attempt in range(args.max_attempts):
        audit_y = None
        reference = None
        if args.mode == "audit":
            y = R.expand_mask(rho_pp, R.L * attempt)
            audit_y = flatten(y)
            reference = R.attempt(key, mu, y)
        out_a = committee.run("a", args.mode,
                              phase_a_inputs(committee.parties, audit_y, member_mu_bits), [])
        c_tilde = bytes(int(v) % 256 for v in re.findall(r"^ctilde_byte (-?\d+)", out_a, re.M))
        assert len(c_tilde) == R.CTILDE_BYTES, "c~ not opened"
        c = R.sample_in_ball(c_tilde)
        c_hat = R.ntt(c)
        ct0 = [R.poly_mul(c_hat, p) for p in key["t0"]]
        if getattr(args, "test_tamper_coordinator", None):
            public_b = tamper_phase_b(args.test_tamper_coordinator, key, c_tilde, c_hat, ct0)
        else:
            public_b = phase_b_public(key, c_tilde, c_hat, ct0)
        out_b = committee.run("b", "random", {}, public_b)
        replay_phase_b(committee, args, public_b)
        accept = int(re.search(r"^accept (-?\d+)", out_b, re.M).group(1))
        record = {"attempt": attempt, "c_tilde": c_tilde.hex(), "accept": accept}
        if args.debug:
            # Test-only: rebuild y = z - c s1 from the debug reveals (the trusted
            # dealer knows s1) and replay the attempt in the FIPS 204 reference.
            z_dbg = parse_vector(out_b, "debug_z")
            cs1 = [R.poly_mul(c_hat, [v % R.Q for v in p]) for p in dealt["s1"]]
            y_rec = [[(z_dbg[R.N * i + j] - cs1[i][j]) % R.Q for j in range(R.N)] for i in range(R.L)]
            replay = R.attempt(key, mu, y_rec)
            w_dbg = parse_vector(out_a, "debug_w")
            record["debug_w_matches"] = w_dbg == [c for poly in replay["w"] for c in poly]
            record["debug_c_tilde_matches"] = replay["c_tilde"] == c_tilde
            record["debug_accept_matches"] = replay["accept"] == bool(accept)
            record["debug_z_ok"] = replay["z_ok"]
            record["debug_r0_ok"] = replay["r0_ok"]
            record["debug_hint_weight"] = replay["hint_weight"]
            y_c = [R.centered(c) for poly in y_rec for c in poly]
            record["debug_y_range_ok"] = max(y_c) <= R.GAMMA1 and min(y_c) > -R.GAMMA1
        if reference is not None:
            record["c_tilde_matches_reference"] = c_tilde == reference["c_tilde"]
            record["accept_matches_reference"] = bool(accept) == reference["accept"]
            assert record["c_tilde_matches_reference"], "c~ differs from the reference"
            assert record["accept_matches_reference"], "accept bit differs from the reference"
        attempts.append(record)
        print(f"attempt {attempt}: accept={accept} c~={c_tilde.hex()[:16]}...", flush=True)
        if accept:
            z = parse_vector(out_b, "z")
            h = parse_vector(out_b, "h")
            z_polys = [z[R.N * i:R.N * (i + 1)] for i in range(R.L)]
            h_polys = [[bool(b) for b in h[R.N * i:R.N * (i + 1)]] for i in range(R.K)]
            return R.sig_encode(c_tilde, z_polys, h_polys), attempts
    return None, attempts


def sign_message_parallel(committee, args, key, message, rnd, member_messages=None):
    """Like sign_message, with S = args.parallel attempts per batch (phases a and b once each).

    Per batch the MPC opens the S challenge seeds and only the 1-based index of the first
    accepted attempt (0: none); z and h are opened for that attempt alone. Attempt
    numbering continues across batches, so in audit mode attempt kappa uses
    ExpandMask(rho'', L * kappa), exactly as sequential FIPS 204 signing does.
    """
    S = args.parallel
    mu = R.message_representative(key["tr"], message)
    member_messages = member_messages or [message] * committee.parties
    member_mu_bits = [mu_bits_of(key["tr"], m) for m in member_messages]
    attempts = []
    rho_pp = R.shake256(key["k_seed"] + rnd + mu, 64) if args.mode == "audit" else None
    for batch in range(-(-args.max_attempts // S)):
        first = batch * S
        audit_y, references = None, None
        if args.mode == "audit":
            ys = [R.expand_mask(rho_pp, R.L * (first + s)) for s in range(S)]
            audit_y = [c for y in ys for c in flatten(y)]
            references = [R.attempt(key, mu, y) for y in ys]
        out_a = committee.run("a", args.mode,
                              phase_a_inputs(committee.parties, audit_y, member_mu_bits), [])
        c_tildes, public = [], flatten(key["t0"])
        for s in range(S):
            c_tilde = bytes(int(v) % 256 for v in re.findall(rf"^ctilde_byte_{s} (-?\d+)", out_a, re.M))
            assert len(c_tilde) == R.CTILDE_BYTES, f"c~ {s} not opened"
            c_hat = R.ntt(R.sample_in_ball(c_tilde))
            ct0 = [R.poly_mul(c_hat, p) for p in key["t0"]]
            public += challenge_public(c_tilde, c_hat, ct0)
            c_tildes.append(c_tilde)
        if getattr(args, "test_tamper_coordinator", None):
            # tamper the last attempt of the batch, so the honest ones before it cannot mask it
            public = tamper_batch_public(args.test_tamper_coordinator, key, c_tildes, S - 1)
        out_b = committee.run("b", "random", {}, public)
        replay_phase_b(committee, args, public)
        index = int(re.search(r"^accept_index (-?\d+)", out_b, re.M).group(1))
        # Attempts before the first accepted one are rejections; the MPC says nothing
        # about the attempts after it.
        for s in range(S):
            accept = None if index and s >= index else int(index == s + 1)
            record = {"attempt": first + s, "batch": batch, "c_tilde": c_tildes[s].hex(), "accept": accept}
            if references is not None:
                record["c_tilde_matches_reference"] = c_tildes[s] == references[s]["c_tilde"]
                assert record["c_tilde_matches_reference"], "c~ differs from the reference"
                if accept is not None:
                    record["accept_matches_reference"] = bool(accept) == references[s]["accept"]
                    assert record["accept_matches_reference"], "accept bit differs from the reference"
            attempts.append(record)
        if references is not None:
            expected = next((s + 1 for s in range(S) if references[s]["accept"]), 0)
            assert index == expected, f"first accepted index {index}, reference {expected}"
        print(f"batch {batch}: attempts {first}..{first + S - 1}, first accepted index {index}", flush=True)
        if index:
            z = parse_vector(out_b, "z")
            h = parse_vector(out_b, "h")
            z_polys = [z[R.N * i:R.N * (i + 1)] for i in range(R.L)]
            h_polys = [[bool(b) for b in h[R.N * i:R.N * (i + 1)]] for i in range(R.K)]
            attempts = attempts[:first + index]  # the signer stops at the first accepted attempt
            return R.sig_encode(c_tildes[index - 1], z_polys, h_polys), attempts
    return None, attempts


def checkpoint_cli_args(cp, public_key_hex):
    out = ["--public-key", public_key_hex]
    for field in CHECKPOINT_FIELDS:
        out += ["--" + field.replace("_", "-"), str(cp[field])]
    if cp.get("vote_root"):  # a version-2 checkpoint
        out += ["--vote-root", cp["vote_root"]]
    return out


def vote_root_of(fields, validator_set, proof_path):
    """Version 2: the vote root of a request's votes, after checking them (more than 2/3 of
    the power on the checkpoint's vote message). Raises ValueError if the check fails."""
    argv = [str(CHECKPOINT_CLI), "member-check-v2", "--validator-set", str(validator_set),
            "--finality-proof", str(proof_path)]
    for field in CHECKPOINT_FIELDS:
        argv += ["--" + field.replace("_", "-"), str(fields[field])]
    check = subprocess.run(argv, capture_output=True, text=True)
    if check.returncode != 0:
        raise ValueError(f"vote check failed: {check.stderr.strip()[-300:]}")
    return json.loads(check.stdout.strip().splitlines()[-1])["vote_root"]


def rotation_cli_args(rot, public_key_hex):
    return ["--chain-id", rot["chain_id"], "--from-epoch", str(rot["from_epoch"]),
            "--old-public-key", public_key_hex,
            "--new-validator-set-hash", rot["new_validator_set_hash"],
            "--new-public-key", rot["new_public_key"]]


def certify(kind, fields, key, signature):
    """Assemble a checkpoint certificate or rotation and verify it independently.

    Returns (encoded hex or None, verified)."""
    pk = key["public_key"].hex()
    if kind == "checkpoint":
        made = subprocess.run([str(CHECKPOINT_CLI), "assemble", "--signature", signature.hex()]
                              + checkpoint_cli_args(fields, pk), capture_output=True, text=True)
        encoded = made.stdout.strip() if made.returncode == 0 else None
        check = subprocess.run([str(CHECKPOINT_CLI), "verify", "--certificate", encoded or "00",
                                "--public-key", pk], capture_output=True, text=True)
    else:
        made = subprocess.run([str(CHECKPOINT_CLI), "assemble-rotation", "--signature",
                               signature.hex()] + rotation_cli_args(fields, pk),
                              capture_output=True, text=True)
        encoded = made.stdout.strip() if made.returncode == 0 else None
        check = subprocess.run([str(CHECKPOINT_CLI), "verify-chain", "--chain-id",
                                fields["chain_id"], "--genesis-epoch", str(fields["from_epoch"]),
                                "--genesis-key", pk, "--rotation", encoded or "00"],
                               capture_output=True, text=True)
    return encoded, check.returncode == 0


def signing_message(kind, fields, key):
    pk = key["public_key"].hex()
    if kind == "checkpoint":
        return bytes.fromhex(sh([str(CHECKPOINT_CLI), "message"]
                                + checkpoint_cli_args(fields, pk)).strip())
    return bytes.fromhex(sh([str(CHECKPOINT_CLI), "rotation-message"]
                            + rotation_cli_args(fields, pk)).strip())


def member_checked_messages(parties, message, validator_set, set_hash, proof_path):
    """Each member's own check before it contributes (simulated here, one call per member).

    Member p runs `latagg-checkpoint member-check` on its own copy of the message,
    the epoch's validator set and the finality proof; it contributes the message only if
    validators holding more than 2/3 of the set's power signed exactly that message.
    Returns the per-member messages, or raises ValueError naming the refusing member."""
    out = []
    for member in range(parties):
        check = subprocess.run([str(CHECKPOINT_CLI), "member-check", "--message", message.hex(),
                                "--validator-set", str(validator_set), "--validator-set-hash",
                                set_hash, "--finality-proof", str(proof_path)],
                               capture_output=True, text=True)
        if check.returncode != 0:
            raise ValueError(f"member {member} refuses: {check.stderr.strip()}")
        out.append(bytes.fromhex(check.stdout.strip()))
    return out


def cometbft_checked_messages(args, parties, kind, message, req, set_hash):
    """Each member checks CometBFT finality itself, through its own node (--member-rpc).

    checkpoint: validators holding more than 2/3 of the epoch's power committed the block
    with this height and hash (qc-cometbft verify).
    rotation: a finalized block at authorization_height contains the transaction
    "qc-rotation=<sha256 of the rotation message>" (qc-cometbft verify-tx)."""
    out = []
    for member in range(parties):
        base = [str(QC_COMETBFT), "verify" if kind == "checkpoint" else "verify-tx",
                "--rpc", args.member_rpc[member], "--chain-id", args.chain_id,
                "--validators-hash", set_hash]
        if kind == "checkpoint":
            cmd = base + ["--height", str(req["height"]), "--block-hash", req["block_hash"]]
        else:
            cmd = base + ["--height", str(req["authorization_height"]),
                          "--tx", "qc-rotation=" + hashlib.sha256(message).hexdigest()]
        check = subprocess.run(cmd, capture_output=True, text=True)
        if check.returncode != 0:
            raise ValueError(f"member {member} refuses: {check.stdout.strip()[-300:]}")
        out.append(message)
    return out


def equivocate(messages, member):
    """Test hook: member `member` derived a different message (as if shown another checkpoint)."""
    if member is None:
        return messages
    messages = list(messages)
    messages[member] = messages[member] + b"!"
    return messages


def sign_and_report(committee, args, key, message, rnd, dealt, keygen_record):
    kind = fields = None
    if args.rotation:
        kind, fields = "rotation", json.loads(pathlib.Path(args.rotation).read_text())
    if args.checkpoint:
        kind, fields = "checkpoint", json.loads(pathlib.Path(args.checkpoint).read_text())
    if kind:
        # The message names the epoch key, so it is built only now that the key exists.
        message = signing_message(kind, fields, key)
    report = {"parties": args.parties, "protocol": args.protocol, "mode": args.mode,
              "message": None if kind else args.message,
              "message_hex": message.hex(), "attempts": []}
    if keygen_record:
        report["keygen"] = keygen_record
    signature = None
    try:
        setup_key(committee, args, key, dealt, keygen_record, report)
        if args.handover and args.stop_after_handover:
            return finish_handover(report, committee, args, key)
        members = equivocate([message] * committee.parties, args.test_equivocate_member)
        signer = sign_message if args.parallel == 1 else (
            lambda c, a, k, m, r, d, *rest: sign_message_parallel(c, a, k, m, r, *rest))
        signature, report["attempts"] = signer(committee, args, key, message, rnd, dealt,
                                                     members)
    finally:
        committee.scrub()

    if signature is None:
        report["measurements"] = committee.measurements
        report["accepted"] = False
        if args.report:
            pathlib.Path(args.report).write_text(json.dumps(report, indent=1))
        raise SystemExit("no attempt accepted")
    report["signature_bytes"] = len(signature)
    report["python_verify"] = R.verify(key["public_key"], message, signature)
    rust = subprocess.run([str(REFERENCE_CLI), "verify", "--public-key", key["public_key"].hex(),
                           "--message", message.hex(), "--signature", signature.hex()],
                          capture_output=True, text=True)
    report["rustcrypto_verify"] = rust.returncode == 0
    if args.mode == "audit":
        expected, _ = R.sign(key, message, rnd)
        report["signature_matches_reference"] = signature == expected
    if kind:
        report["certificate"], report["certificate_verify"] = certify(kind, fields, key, signature)
        if args.certificate_out and report["certificate"]:
            pathlib.Path(args.certificate_out).write_text(report["certificate"] + "\n")
    report["measurements"] = committee.measurements
    report["public_key"] = key["public_key"].hex()
    report["signature"] = signature.hex()
    print(json.dumps({k: v for k, v in report.items() if k not in (
        "attempts", "measurements", "public_key", "signature", "certificate", "message_hex")}))
    if args.report:
        pathlib.Path(args.report).write_text(json.dumps(report, indent=1))
    ok = report["python_verify"] and report["rustcrypto_verify"] and report.get(
        "signature_matches_reference", True)
    if kind:
        ok = ok and report.get("certificate_verify") is True
    sys.exit(0 if ok else 1)


def write_atomic(path, text):
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_text(text)
    os.replace(tmp, path)


def abort_reason(error):
    """The line of an MPC failure that says why it aborted, for the service log."""
    text = str(error)
    for marker in ("committee members disagree on the message", "members' outputs disagree",
                   "runtime_error", "Fatal error", "refuses", "Refused"):
        for line in text.splitlines():
            if marker in line:
                return line.strip()[:200]
    return text.splitlines()[0][:200] if text else type(error).__name__


def epoch_service(committee, args, key, rnd, dealt, keygen_record):
    """Serve one epoch: sign checkpoint requests until the rotation to the next key.

    Service directory layout:
      public_key.hex            written once the key exists (the epoch key)
      inbox/NAME.json           requests, processed in name order; write them atomically
                                {"type": "checkpoint", "height", "block_hash", "finality_proof"}
                                {"type": "rotation", "new_public_key", "new_validator_set_hash",
                                 "finality_proof"}
                                (with --finality cometbft: no finality_proof; checkpoints are
                                 checked against the chain, and a rotation names the
                                 "authorization_height" of its qc-rotation transaction)
    The epoch's validator set (--validator-set) is fixed for the epoch; checkpoints carry its
    hash. Every request must carry a finality proof: votes, by validators holding more than
    2/3 of that set's power, on the exact message the committee will sign. Each member checks
    it on its own; a request any member refuses is not signed.
      out/NAME.cert, out/NAME.json   the certificate (hex) and its signing record
      done/NAME.json            processed requests
      stop                      create to end the epoch without a rotation
    The key shares are scrubbed only on a deliberate end (Task 8 step 0): on `stop`; after a
    legacy rotation; or, under dytallix finality, once every member's node shows the signed
    rotation's new key in force. A crash, an exception or the idle timeout keeps them, so a
    restart can resume instead of re-anchoring.
    """
    d = pathlib.Path(args.service_dir)
    inbox, out, done = d / "inbox", d / "out", d / "done"
    for path in (inbox, out, done):
        path.mkdir(parents=True, exist_ok=True)
    report = {"parties": args.parties, "protocol": args.protocol, "chain_id": args.chain_id,
              "epoch": args.epoch, "served": []}
    if keygen_record:
        report["keygen"] = keygen_record
    ok = True
    report["scrubbed"] = False
    rotation_signed, last_in_force_ask = False, 0.0
    if args.finality == "dytallix":
        set_hash = None  # each member reads its own node; the scheduler holds no chain data
    elif args.finality == "cometbft":
        set_hash = args.validator_set_hash  # the epoch's CometBFT validators_hash
    else:
        set_hash = sh([str(CHECKPOINT_CLI), "validator-set-hash", "--validator-set",
                       args.validator_set]).strip()
    report["finality"] = args.finality
    report["validator_set_hash"] = set_hash
    # no try/finally scrub (Task 8 step 0): an exception keeps the key shares
    setup_key(committee, args, key, dealt, keygen_record, report)
    write_atomic(d / "public_key.hex", key["public_key"].hex() + "\n")
    if args.finality == "dytallix":
        # a restarted service learns a rotation signed before it from the members (review fix 2)
        rotation_signed = committee.rotation_signed()
        report["certified"] = True
    print(f"epoch {args.epoch}: serving {d}", flush=True)
    last_height, idle_since = None, time.time()
    # Task 8a step 2: under dytallix finality nothing is signed until every seat holder's
    # self-check serves this key. Until then no request is checked, attempted or moved; the
    # shares are kept and the lag grows. (The scheduler keygens fresh today; resuming
    # persisted shares after a restart is Task 9's daemon, which reuses this gate.)
    quorum_ok, last_quorum_ask = args.finality != "dytallix", None
    while True:
        requests = sorted(inbox.glob("*.json"))
        if requests and not quorum_ok:
            if last_quorum_ask is None or time.time() - last_quorum_ask >= getattr(args, "quorum_poll_s", 60):
                last_quorum_ask = time.time()
                report["quorum"] = committee.quorum_check(hashlib.sha3_256(key["public_key"]).hexdigest())
                quorum_ok = report["quorum"]["ok"] is True
                if not quorum_ok:
                    print(f"epoch {args.epoch}: no quorum, no attempt: {report['quorum']['error']}", flush=True)
            if not quorum_ok:
                requests = []  # no attempt: nothing checked, signed or moved
        if not requests:
            if (d / "stop").exists():
                report["ended_by"] = "stop"
                committee.scrub()
                report["scrubbed"] = True
                break
            if rotation_signed and time.time() - last_in_force_ask >= getattr(args, "in_force_poll_s", 60):
                last_in_force_ask = time.time()
                if committee.scrub_if_new_key_in_force():
                    report["ended_by"] = "new key in force"
                    report["scrubbed"] = True
                    break
            if time.time() - idle_since > args.service_idle_timeout and not rotation_signed:
                # with a signed rotation the service keeps asking until the members scrub
                # (review fix 1): an idle exit would leave the outgoing shares forever
                report["ended_by"] = "no quorum" if "quorum" in report and not quorum_ok else "idle timeout"
                ok = False
                break
            time.sleep(0.5)
            continue
        path = requests[0]
        name = path.stem
        entry = {"request": name}
        try:
            req = json.loads(path.read_text())
            kind = req["type"]
            if args.finality == "dytallix":
                # P2-SIG: the scheduler only triggers. Members check finality on their own
                # nodes and derive the message; the scheduler relays nothing they sign.
                # A rotation (Task 6) is relayed as is: each member checks it against its
                # own node and its own incoming keygen state.
                if kind not in ("checkpoint", "rotation"):
                    raise ValueError(f"{kind!r} requests are not served under dytallix finality")
                fields = {}
                if kind == "checkpoint":
                    fields = {"height": int(req["height"])}
                    if last_height is not None and fields["height"] <= last_height:
                        raise ValueError(f"height {fields['height']} is not above {last_height}")
                members = committee.check_request(name, req, None)
                message = members[0]
            elif kind == "checkpoint":
                fields = {"chain_id": args.chain_id, "epoch": args.epoch,
                          "height": int(req["height"]), "block_hash": req["block_hash"],
                          "validator_set_hash": set_hash}
                if last_height is not None and fields["height"] <= last_height:
                    raise ValueError(f"height {fields['height']} is not above {last_height}")
                if args.certificate_version == 2:
                    # the coordinator's own copy of R: members compute theirs, and a
                    # certificate is assembled only if the committee signed this one
                    proof_path = d / "work" / f"{name}.votes.json"
                    proof_path.parent.mkdir(exist_ok=True)
                    proof_path.write_text(json.dumps(req["finality_proof"]))
                    fields["vote_root"] = vote_root_of(fields, args.validator_set, proof_path)
            elif kind == "rotation":
                fields = {"chain_id": args.chain_id, "from_epoch": args.epoch,
                          "new_public_key": req["new_public_key"],
                          "new_validator_set_hash": req["new_validator_set_hash"]}
            else:
                raise ValueError(f"unknown request type {kind!r}")
            if args.finality != "dytallix":
                message = signing_message(kind, fields, key)
            if args.finality == "dytallix":
                pass  # checked above
            elif getattr(committee, "members_check", False):
                # each member checks finality and builds the message on its own host
                members = committee.check_request(name, req, message)
            elif args.finality == "cometbft":
                members = cometbft_checked_messages(args, committee.parties, kind, message,
                                                    req, set_hash)
            else:
                proof_path = d / "work" / f"{name}.proof.json"
                proof_path.parent.mkdir(exist_ok=True)
                proof_path.write_text(json.dumps(req["finality_proof"]))
                members = member_checked_messages(committee.parties, message,
                                                  args.validator_set, set_hash, proof_path)
        except (ValueError, KeyError, json.JSONDecodeError, subprocess.CalledProcessError) as e:
            entry.update({"accepted": False, "error": str(e)})
            write_atomic(out / f"{name}.json", json.dumps(entry, indent=1))
            os.replace(path, done / path.name)
            report["served"].append(entry)
            print(f"request {name}: rejected ({e})", flush=True)
            continue
        t0 = time.time()
        signature, attempts, aborts = None, [], []
        for tries in range(1, args.request_retries + 2):
            try:
                if tries > 1 and getattr(committee, "members_check", False):
                    # members check again: a transient fault may have cleared, and the
                    # re-check discards any half-finished attempt on their side
                    members = committee.check_request(name, req, message)
                if args.parallel == 1:
                    signature, attempts = sign_message(committee, args, key, message, rnd,
                                                       dealt, members)
                else:
                    signature, attempts = sign_message_parallel(committee, args, key, message,
                                                                rnd, members)
                break
            except (RuntimeError, AssertionError, ValueError) as e:
                # An MPC abort (a member deviated, crashed or disagreed), or a member that
                # refused a phase. Security with abort makes this a liveness cost only.
                aborts.append(str(e)[:600])
                print(f"request {name}: try {tries} of {args.request_retries + 1} aborted: "
                      f"{abort_reason(e)}", flush=True)
        entry.update({"type": kind, "tries": tries, "attempts": len(attempts),
                      "seconds": round(time.time() - t0, 1)})
        if aborts:
            entry["aborts"] = aborts
        if signature is None and len(aborts) == tries:
            # every try aborted: record the request as failed and keep serving the epoch
            entry.update({"accepted": False, "error": f"MPC aborted on all {tries} tries"})
            report["failed_requests"] = report.get("failed_requests", 0) + 1
        elif signature is None:
            entry.update({"accepted": False, "error": "no attempt accepted"})
            ok = False
        elif args.finality == "dytallix":
            # every member assembled sigma itself (step 3); they must all hold this one
            theirs = {r.get("signature") for r in committee.last_replies}
            agree = theirs == {signature.hex()}
            # every member submits; if none is done (say every node was briefly down), ask
            # again up to request_retries times: a member's submit is idempotent
            for submit_try in range(args.request_retries + 1):
                outcomes = committee.submit(name)
                landed = any(o.get("done") for o in outcomes)  # not `done`: the done/ dir
                if landed:
                    break
                time.sleep(2)
            entry["submit_tries"] = submit_try + 1
            if not landed:
                # signed but not sent: this service will not ask again (the Task 9 daemon does)
                entry["submit_pending"] = True
            entry.update({"accepted": True, "members_signatures_agree": agree,
                          "submitted": [{k: o.get(k) for k in ("outcome", "done", "code", "log",
                                                                "last_certified_epoch", "error")
                                         if o.get(k) is not None} for o in outcomes]})
            ok = ok and agree and landed
            if kind == "checkpoint":
                last_height = fields["height"]
                # done (admitted, in mempool, stale) is not proof the epoch is on chain: ask
                # every member's node (review fix 3); reported apart from ok
                entry["certified"] = committee.certified(int(req["epoch"]),
                                                         getattr(args, "certified_wait_s", 60))
                report["certified"] = report["certified"] and entry["certified"]
        else:
            encoded, verified = certify(kind, fields, key, signature)
            entry.update({"accepted": True, "certificate_verify": verified})
            ok = ok and verified
            if encoded:
                write_atomic(out / f"{name}.cert", encoded + "\n")
            if fields.get("vote_root"):
                # the vote set the certificate commits to, kept for openings (the members
                # keep their own copies too)
                write_atomic(out / f"{name}.votes.json", json.dumps(req["finality_proof"]))
            if kind == "checkpoint":
                last_height = fields["height"]
        write_atomic(out / f"{name}.json", json.dumps(entry, indent=1))
        os.replace(path, done / path.name)
        report["served"].append(entry)
        if signature is None:
            print(f"request {name}: {kind} failed ({entry['error']})", flush=True)
        else:
            print(f"request {name}: {kind} signed in {entry['attempts']} attempts "
                  f"(try {tries}), verified={entry.get('certificate_verify')}"
                  + (f", submitted={[o.get('outcome') for o in entry['submitted']]}"
                     if "submitted" in entry else ""), flush=True)
        idle_since = time.time()
        if kind == "rotation" and signature is not None and args.finality != "dytallix":
            # legacy finality: the rotation ends the epoch. Dytallix (P2-R48): the old key
            # keeps certifying epochs before effective_epoch; members refuse later ones.
            report["ended_by"] = "rotation"
            committee.scrub()
            report["scrubbed"] = True
            break
        if kind == "rotation" and signature is not None:
            rotation_signed = True
    report["measurements"] = committee.measurements
    report["public_key"] = key["public_key"].hex()
    report["ok"] = ok
    print(json.dumps({k: v for k, v in report.items() if k not in ("measurements", "public_key")}))
    if args.report:
        pathlib.Path(args.report).write_text(json.dumps(report, indent=1))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
