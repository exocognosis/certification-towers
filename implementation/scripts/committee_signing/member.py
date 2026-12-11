#!/usr/bin/env python3
"""A committee member: one per validator host, running that validator's seats.

The coordinator (run_committee_signing.py --members) only schedules. Everything that
decides what is signed or what is opened is computed here, from this member's own
configuration, validator set, chain view and MPC outputs:

  seats        The member computes the whole party map itself with the floor rule
               s_v = floor(w(v) S / W), parties numbered in validator order, and rejects a
               manifest that places parties differently.
  identities   It makes its own TLS key per seat (CN=P<i>, as MP-SPDZ expects). Only the
               certificates leave this host; the coordinator relays them. With
               "peer_fingerprints" in the configuration, peers' certificates are pinned;
               without it they are accepted as relayed, and every reply says so.
  program      It compiles the signing program from its own checkout. The coordinator
               compares the bytecode hashes members report and refuses to start unless
               they agree; no member ever runs bytecode it did not compile.
  inputs       It writes every input of its own parties, private and public:
               - mu, from the message it built and checked itself (its own finality check);
               - phase b's public t0, c~, NTT(c) and c t0, from its own keygen and phase a
                 outputs (the program's coordinator binding is then a second line of
                 defence, not the only one);
               - rho and A, from its own coin output.
  order        It refuses a phase a for a request it has not checked, a phase b without
               the matching phase a, a second coin or keygen in an epoch, a checkpoint
               height that is not above the last one it signed, and anything after the
               epoch's rotation.

Usage (one JSON request on stdin, one JSON reply on stdout; exit 1 with {"error": ...}):

  member.py --config MEMBER.json enroll           {"epoch": E}  (dytallix: and "seats_height": e x
      epoch_length; Rule admit: e above every key the chain holds, R_key runs per index across
      MPC epochs in state/key-setup-ledger.json, an index with an adopted key closed, n_rec = 0)
  member.py --config MEMBER.json install-manifest {"epoch": E, "manifest": {...}}
  member.py --config MEMBER.json prepare          {"epoch": E, "phases": [...]}
  member.py --config MEMBER.json check            {"epoch": E, "request_id": ID, "request": {...}}
  member.py --config MEMBER.json run              {"epoch": E, "phase": P, "slot": N, "request_id": ID}
  member.py --config MEMBER.json submit           {"epoch": E, "request_id": ID}  (dytallix: own node;
                                                   certificates and rotations)
  member.py --config MEMBER.json authorise        {"epoch": E, "effective_epoch": T, "new_public_key": HEX}
      (dytallix, an incoming member: its roster-key authorisation of its own new key, P2-R67)
  member.py --config MEMBER.json ready            {"epoch": E, "phase": "coin" | "keygen", "attempt": N}
      (dytallix, an incoming member: its roster-signed setup ready item, relay-free keygen)
  member.py --config MEMBER.json scrub          {"epoch": E, "when": "stop" | "new_key_in_force"}
  member.py --config MEMBER.json status           {"epoch": E, "tower_epoch": T (optional)}
      (read only: stage, last_slot, rotation_signed; with tower_epoch, whether this member's
       own node shows tower epoch T certified: /tower/status last_certified_epoch >= T)

Over ssh, an authorized_keys entry can force `member.py --config MEMBER.json --ssh`, which
reads the command name from SSH_ORIGINAL_COMMAND and allows only the commands above.

Configuration (JSON):
  {"validator_index": 0, "validator_set": "set.json", "seats": 255,
   "chain_id": "my-chain", "address": "10.0.0.2", "mpspdz": "/opt/mp-spdz",
   "state": "/var/lib/committee-member", "protocol": "malicious-atlas-party.x",
   "port_min": 14336, "port_max": 16383,
   "finality": "mldsa-votes" | "cometbft" | "dytallix", "rpc": "http://127.0.0.1:26657",
   "validator_set_hash": HEX (cometbft only), "latagg_checkpoint": PATH,
   "certificate_version": 1 | 2 (2 for mldsa-votes or dytallix; dytallix needs 2),
   "epoch_length": E (dytallix, required: must equal the chain's),
   "require_floor_guarantee": true, "peer_fingerprints": {"3": SHA256_HEX, ...},
   "batch_size": 100000, "theta": "parity", "parallel": 1, "batches": 1,
   "share_vault": {"kms": "local", "key_file": PATH} | {"kms": "aws", "key_id": ARN, "region": R}
       (optional, G7: key shares sealed between runs; scrub destroys the data key; aws untested),
   "test": {"equivocate": false, "equivocate_heights": [], "abort_phase_a": 0}}

With "dytallix" finality a checkpoint request is {"type": "checkpoint", "epoch": TOWER_EPOCH,
"height": H, "block_hash": HEX, "digest": HEX, "message": HEX (optional)}. The member reads
only its own node ("rpc") and derives the Dytallix tower certificate message itself with
`latagg-checkpoint dytallix-message`; it refuses unless H = epoch x epoch_length, the epoch
is above the last certified one, the tower is not frozen, the chain's key in force is this
epoch's key, its node is at height H+2 or more, and the request's block_hash, digest (R)
and message equal what it derived. A rotation request is {"type": "rotation",
"effective_epoch": E, "new_public_key": HEX, "incoming_epoch": MPC_EPOCH} (Plan 2 Task 6): with
"rotation_key_source": "own-keygen" (P2-R39) the member signs committee-rotation/v1 with this
state's key only if the new key is its own key from MPC epoch incoming_epoch's finished keygen
(P2-R40), it checked no other rotation under this key, and its node says admit_rotation would
admit it (see rotation_from_node). submit sends the 5,302 B rotation as committee_rotation.

The "test" settings exist only to exercise aborts: "equivocate" makes this member derive a
different message for every request ("equivocate_heights": for checkpoints at those
heights), and "abort_phase_a": k makes it enter a wrong mu in its first k phase-a runs.

`mpspdz` is a built MP-SPDZ directory that this member only reads. Each epoch runs in its
own work directory under `state`: symbolic links to the build, plus the member's own
Programs, Player-Data and Persistence. Persistence holds this member's key shares; `scrub`
overwrites and deletes them.
"""
import argparse
import base64
import contextlib
import fcntl
import hashlib
import http.client
import json
import os
import pathlib
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import hosts as HOSTS  # noqa: E402
import mldsa65_ref as R  # noqa: E402
import run_committee_signing as RCS  # noqa: E402
import session as SESSION  # noqa: E402
import share_vault as SV  # noqa: E402

ROTATION_KEY_SOURCES = ("own-keygen", "incoming-quorum")
COMMANDS = ("enroll", "install-manifest", "prepare", "check", "run", "submit", "scrub", "status",
            "self-check", "prune", "authorise", "authorise-rekey", "ready")
OWN_DIRS = ("Programs/Source", "Programs/Schedules", "Programs/Bytecode",
            "Programs/Public-Input", "Player-Data", "Persistence", "logs")
IP_FILE = "Player-Data/committee-hosts"
RPC_LIMIT = 16 << 20  # bytes per node RPC reply
MAX_VALIDATORS = 10_000  # a validator total above this is refused (P2-R37)
# OpenSSL 3.5+ for ML-DSA-65 party certificates (macOS's /usr/bin/openssl is LibreSSL, which has
# no ML-DSA); LATAGG_OPENSSL overrides
OPENSSL = os.environ.get("LATAGG_OPENSSL") or next(
    (p for p in ("/opt/homebrew/opt/openssl@3/bin/openssl",) if os.path.exists(p)), "openssl")
PUBLIC_KEY_BYTES = 1952  # ML-DSA-65; a rotation's new key (Dytallix wire PUBLIC_KEY_BYTES)


class Refused(Exception):
    """The member declines the job; the reply names why."""


# ---------------------------------------------------------------- caps and the bad-seed rule

# Attempt cap per message representative mu (paper: Thm. rej, Cor. batch, Prop. deadline). The
# simulation of opened rejected attempts needs A_all <= kappa_max Q_S however the coordinator picks
# messages, so each member counts and refuses on its own. 512 is the paper's analysis value; the
# deadline proposition needs at least 112 at S = 8 (95% lower bound on acceptance, J = 7, 2^-20).
DEFAULT_KAPPA_MAX = 512
# Key-setup runs per key (Prop. keybias): a corrupt member that aborts after seeing rho or t can
# force a restart and so choose among keys; R_key bounds the choice (2^8 costs 8 bits).
DEFAULT_R_KEY = 256
# Attempts per epoch key over its whole life (route note, eps_MPC): the MPC term grows with A_tot,
# the phase-a runs under one key, and is quoted at A_tot = 2^40. kappa_max bounds attempts per mu
# only, so without this cap A_tot grows with the number of messages. Counted in the epoch state.
DEFAULT_A_MAX = 2 ** 40


def rank_mod_q(rows):
    """Rank over Z_q of a small matrix (rows of integers), by Gauss-Jordan elimination."""
    m = [[x % R.Q for x in row] for row in rows]
    rank = 0
    for c in range(len(m[0]) if m else 0):
        piv = next((i for i in range(rank, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][c], R.Q - 2, R.Q)
        m[rank] = [x * inv % R.Q for x in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % R.Q for x, y in zip(m[i], m[rank])]
        rank += 1
    return rank


def rank_defect_of(a_hat):
    """d = min over the K choices of K-1 = L rows I of d_I = sum over the N NTT slots of
    (L - rank of A_hat[I] at that slot). Lemma minent(b): H_inf >= 1281.8 - 20 d (ML-DSA-65)."""
    best = None
    for drop in range(R.K):
        rows = [r for r in range(R.K) if r != drop]
        d = sum(R.L - rank_mod_q([[a_hat[r][s][j] for s in range(R.L)] for r in rows]) for j in range(R.N))
        best = d if best is None else min(best, d)
    return best


def rank_defect(rho):
    """The rank defect of ExpandA(rho): a function of the public seed alone (FIPS 204 samples A
    in the NTT domain), so every honest member computes the same value."""
    return rank_defect_of(R.expand_a(bytes(rho)))


def check_dealt_seed(rho):
    """The members' side of the dealer's matching check (Remark badseeds): refuse to adopt a
    dealt key whose public seed has a nonzero rank defect. A handover keeps the key and its d."""
    d = rank_defect(rho)
    if d:
        raise Refused(f"the dealt key's seed has rank defect {d}: a dealer must resample rho until d = 0")
    return d


# ---------------------------------------------------------------- seats

def floor_seats(powers, seats):
    """Floor apportionment: validator v gets floor(w(v) S / W) seats.

    Returns, per validator, the list of its party indices; parties are numbered in
    validator order. If 3 wt(C) <= W and S > 3N, the corrupt seats are fewer than half."""
    total = sum(powers)
    if total <= 0 or any(p < 0 for p in powers):
        raise ValueError("validator powers must be non-negative with a positive total")
    out, next_party = [], 0
    for power in powers:
        count = power * seats // total
        out.append(list(range(next_party, next_party + count)))
        next_party += count
    return out


def load_powers(path):
    return [int(v["power"]) for v in json.loads(pathlib.Path(path).read_text())["validators"]]


# ---------------------------------------------------------------- the member

EPHEMERAL_LOW = 32768  # Linux's default ip_local_port_range starts here


def local_ephemeral_range():
    """This host's ephemeral port range (lo, hi), or None where the kernel does not say (non-Linux)."""
    try:
        lo, hi = pathlib.Path("/proc/sys/net/ipv4/ip_local_port_range").read_text().split()
        return int(lo), int(hi)
    except (OSError, ValueError):
        return None


def session_ports(mpc_epoch, slot, n, port_min, port_max, batch=0, batches=1):
    """First party port of a run. Each live MPC epoch (an outgoing signing beside an incoming
    keygen) gets its own half of [port_min, port_max]; inside it, slot rotates over n + 1 wide
    blocks, so consecutive runs never bind the ports the previous run just released.
    With b batches (proposed P2-R89) a slot's block is b (n + 1) wide and batch j takes its
    j-th n + 1 ports: batches never share ports, and b = 1 is the derivation above."""
    half = (port_max - port_min + 1) // 2
    stride = n + 1
    slots = half // (stride * batches)
    if slots < 2:
        runs = f"{n} parties" if batches == 1 else f"{n} parties x {batches} batches"
        raise ValueError(f"ports {port_min}..{port_max} hold fewer than 2 runs of {runs} per MPC epoch")
    return port_min + (mpc_epoch % 2) * half + (slot % slots) * stride * batches + batch * stride


class Member:
    def __init__(self, config_path):
        self.config_path = pathlib.Path(config_path).resolve()
        self.cfg = json.loads(self.config_path.read_text())
        base = self.config_path.parent
        self.path = lambda key: (base / self.cfg[key]).resolve()
        self.mpspdz = self.path("mpspdz")
        self.state_root = self.path("state")
        # G7: key shares sealed at rest between runs (share_vault.py); absent = plain files
        self.vault_kms = SV.kms_from_config(self.cfg["share_vault"], base) if "share_vault" in self.cfg else None
        self.protocol = self.cfg.get("protocol", "malicious-atlas-party.x")
        self.theta = self.cfg.get("theta", "parity")
        self.parallel = int(self.cfg.get("parallel", 1))
        self.batches = self.cfg.get("batches", 1)  # independent S-attempt MPC batches per window (P2-R89)
        if not is_uint(self.batches) or self.batches < 1:
            raise ValueError(f"batches {self.batches!r} is not an integer >= 1")
        self.batch = int(self.cfg.get("batch_size", RCS.DEFAULT_BATCH_SIZE))
        # read from this member's own config only, never from a request (member-side caps)
        self.kappa_max = self.cfg.get("kappa_max", DEFAULT_KAPPA_MAX)
        self.r_key = self.cfg.get("r_key", DEFAULT_R_KEY)
        self.a_max = self.cfg.get("a_max", DEFAULT_A_MAX)
        for name, value in (("kappa_max", self.kappa_max), ("r_key", self.r_key), ("a_max", self.a_max)):
            if not is_uint(value) or value < 1:
                raise ValueError(f"{name} must be an integer >= 1, not {value!r}")
        # one signing window launches batches x parallel attempts (P2-R89), all charged at launch
        self.attempts_per_window = self.parallel * int(self.batches)
        if self.kappa_max < self.attempts_per_window:
            raise ValueError(f"kappa_max {self.kappa_max} is below one window of "
                             f"{self.attempts_per_window} attempts ({self.batches} x {self.parallel})")
        if self.a_max < self.kappa_max:
            raise ValueError(f"a_max {self.a_max} is below kappa_max {self.kappa_max}")
        self.cli = pathlib.Path(self.cfg.get("latagg_checkpoint", RCS.CHECKPOINT_CLI))
        self.qc_cometbft = pathlib.Path(self.cfg.get("qc_cometbft", RCS.QC_COMETBFT))
        self.version = int(self.cfg.get("certificate_version", 1))
        self.finality = self.cfg.get("finality", "mldsa-votes")
        if self.finality == "dytallix":
            if self.version != 2:
                raise ValueError("dytallix finality signs tower certificates, which commit to "
                                 "a vote root: set certificate_version 2")
            self.epoch_length = self.cfg.get("epoch_length")
            if not is_uint(self.epoch_length) or self.epoch_length < 1:
                raise ValueError("dytallix finality needs the chain's tower epoch length pinned: "
                                 "set an integer epoch_length >= 1")
        elif self.version == 2 and self.cfg.get("finality", "mldsa-votes") != "mldsa-votes":
            raise ValueError("certificate version 2 is built for mldsa-votes finality only")
        powers = load_powers(self.path("validator_set"))
        self.allocation = floor_seats(powers, int(self.cfg["seats"]))
        self.index = int(self.cfg["validator_index"])
        self.parties = self.allocation[self.index]
        self.n = sum(len(a) for a in self.allocation)
        if not self.parties:
            raise ValueError(f"validator {self.index} holds no seat at S = {self.cfg['seats']}")
        if self.n < 3:
            raise ValueError(f"the committee has {self.n} seats; the MPC needs at least 3")
        if self.cfg.get("require_floor_guarantee", True) and not int(self.cfg["seats"]) > 3 * len(powers):
            raise ValueError(f"the floor rule's guarantee needs S > 3N: S = {self.cfg['seats']}, "
                             f"N = {len(powers)} (set require_floor_guarantee false for tests)")
        # pinned roster (P2-R45, P2-R55): required under dytallix finality, enforced when present
        self.roster, self.roster_key, self.roster_addresses = None, None, {}
        if self.cfg.get("roster"):
            self.roster = SESSION.load_roster(self.path("roster"))
            # it may pin more validators (a joiner's key, for incoming authorisations, P2-R67);
            # the session covers the set's validators only
            if not set(range(len(self.allocation))) <= set(self.roster):
                raise ValueError("the roster must list every validator of the set")
            if self.roster[self.index][0] != self.cfg["address"]:
                raise ValueError(f"this member's address {self.cfg['address']} is not its roster address "
                                 f"{self.roster[self.index][0]}")
            self.roster_key = SESSION.load_roster_key(self.path("roster_key"))
            self.roster_addresses = SESSION.load_roster_addresses(self.path("roster"))
            if self.roster_key["public_key"] != self.roster[self.index][1]:
                raise ValueError("this member's roster key is not the one its roster entry pins")
        if self.finality == "dytallix":
            if self.roster is None:
                raise ValueError("dytallix finality needs a pinned roster (P2-R45): set roster and roster_key")
            if self.cfg.get("rotation_key_source") not in ROTATION_KEY_SOURCES:
                raise ValueError('dytallix finality needs rotation_key_source "own-keygen" (P2-R39) '
                                 'or "incoming-quorum" (P2-R67)')

    # --- epoch state ------------------------------------------------------------

    def epoch_dir(self, epoch):
        return self.state_root / f"epoch-{int(epoch)}"

    def work(self, epoch):
        return self.epoch_dir(epoch) / "mp-spdz"

    def load(self, epoch):
        path = self.epoch_dir(epoch) / "state.json"
        return json.loads(path.read_text()) if path.exists() else {"epoch": int(epoch), "stage": "new"}

    def save(self, state):
        path = self.epoch_dir(state["epoch"]) / "state.json"
        RCS.write_atomic(path, json.dumps(state, indent=1))

    # --- key-setup ledger (Rules admit and rot, Prop. keybias; dytallix finality) -------
    # The R_key budget is per tower index e = seats_height / epoch_length, not per MPC epoch:
    # one file across MPC epochs, so a fresh MPC epoch for the same index gets no fresh budget.
    # A coin charges it before the epoch state (a crash between the two over-counts, the safe
    # side). n_rec = 0: an index whose key was adopted, or whose budget is spent, is closed.
    # scrub never touches it.

    @contextlib.contextmanager
    def ledger(self):
        """The ledger, read and written under an exclusive lock; changes are saved on exit,
        nothing if the body raises."""
        self.state_root.mkdir(parents=True, exist_ok=True)
        path = self.state_root / "key-setup-ledger.json"
        with open(self.state_root / ".key-setup-ledger.lock", "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not path.exists() and any((d / "state.json").exists() and "key_index" in json.loads(
                    (d / "state.json").read_text()) for d in self.state_root.glob("epoch-*")):
                # fail closed: an epoch of this member already ran under the ledger, so a
                # missing ledger was lost, and a fresh one would restore spent runs
                raise Refused("the key-setup ledger is missing but this member's epochs used it; "
                              "restore it (refusing to start a fresh budget)")
            ledger = json.loads(path.read_text()) if path.exists() else \
                {"chain_id": self.cfg["chain_id"], "indices": {}}
            if ledger.get("chain_id") != self.cfg["chain_id"]:
                raise Refused(f"the key-setup ledger is for chain {ledger.get('chain_id')!r}")
            before = json.dumps(ledger, sort_keys=True)
            yield ledger
            if json.dumps(ledger, sort_keys=True) != before:
                RCS.write_atomic(path, json.dumps(ledger, indent=1, sort_keys=True))

    def key_index_of(self, seats_height):
        if seats_height % self.epoch_length:
            raise Refused(f"seats_height {seats_height} is not a tower epoch boundary (epoch length "
                          f"{self.epoch_length}): a key setup is for one index")
        return seats_height // self.epoch_length

    def admit_key_index(self, ledger, index):
        """Rule admit (ii)-(iii) with n_rec = 0 ((i), the seat, is the seat vector at e E).
        Refused unless the index is above the chain's floor max(last_certified_epoch,
        current_effective_epoch, a pending key's effective_epoch): the index the chain
        schedules next, above every key it holds (a pending key does not stall the next setup;
        a chain with no key yet admits its first key's own epoch, current_effective_epoch),
        is not below an index this member already set up, has no adopted key and has runs
        left under R_key. Returns its ledger entry (created if new)."""
        tower, keys = self.tower_status(), self.tower_keys()
        last, current = tower.get("last_certified_epoch"), keys.get("current_effective_epoch")
        pending = keys.get("pending")
        if pending is not None and not isinstance(pending, dict):
            raise Refused(f"/tower/keys: pending {pending!r} is not an object or null")
        pending_epoch = pending.get("effective_epoch") if pending else 0
        if not all(is_uint(v) for v in (0 if last is None else last, current, pending_epoch)):
            raise Refused("/tower/status or /tower/keys: the key schedule is not integers")
        # genesis: a chain that holds no key yet schedules its first key's own epoch
        genesis = not keys.get("current_key_id_hex") and pending is None
        floor = max(last or 0, current - 1 if genesis else current, pending_epoch)
        if index <= floor:
            raise Refused(f"key index {index} is at or below the chain's floor {floor} (last certified "
                          f"{last}, current key from {current}{' (none yet)' if genesis else ''}, pending from "
                          f"{pending_epoch if pending else None}): not the index scheduled next")
        indices = ledger["indices"]
        top = max((int(e) for e in indices), default=None)
        if top is not None and index < top:
            raise Refused(f"key index {index} is below index {top}, already set up by this member")
        entry = indices.get(str(index), {})
        if entry.get("adopted"):
            raise Refused(f"index {index} already has an adopted key (MPC epoch "
                          f"{entry['adopted']['mpc_epoch']}); n_rec = 0")
        if entry.get("runs_used", 0) >= self.r_key:
            raise Refused(f"key-setup run cap reached for index {index}: {entry['runs_used']} runs "
                          f"of r_key {self.r_key}, over MPC epochs {entry.get('mpc_epochs')}")
        return indices.setdefault(str(index), {"runs_used": 0, "mpc_epochs": [], "adopted": None})

    def run_id(self, state):
        """The key's run identifier, from public values equal on every member of the run:
        chain, index, MPC epoch and rho (fresh per coin). Not the run count: that is each
        member's own, and a crash between ledger and state can leave it one high.
        committee-rotation/v2 carries it."""
        chain = self.cfg["chain_id"].encode()
        return hashlib.sha3_256(b"core/key-setup-run/v1" + len(chain).to_bytes(4, "big") + chain
                                + int(state["key_index"]).to_bytes(8, "big")
                                + int(state["epoch"]).to_bytes(8, "big")
                                + bytes.fromhex(state["rho"])).hexdigest()

    def make_work(self, epoch):
        """The epoch's work directory: links to the build, own Programs/Player-Data/Persistence."""
        work = self.work(epoch)
        for rel in OWN_DIRS:
            (work / rel).mkdir(parents=True, exist_ok=True)
        for entry in self.mpspdz.iterdir():
            if entry.name in ("Programs", "Player-Data", "Persistence"):
                continue
            link = work / entry.name
            if entry.name == "compile.py":
                # a copy, not a link: the compiler also looks for sources next to compile.py's
                # real path, which would find the build's own copy of the program
                link.write_bytes(entry.read_bytes())
            elif not link.is_symlink() and not link.exists():
                link.symlink_to(entry)
        for entry in (self.mpspdz / "Programs").iterdir():
            link = work / "Programs" / entry.name
            if entry.name not in ("Source", "Schedules", "Bytecode", "Public-Input") \
                    and not link.is_symlink() and not link.exists():
                link.symlink_to(entry)
        return work

    # --- batches (proposed P2-R89) -------------------------------------------------
    # Batch 0 runs in the epoch's work directory, as with one batch. Batch j >= 1 runs in its own
    # directory beside it: links to batch 0's programs, build and certificates, and its own
    # Persistence (key-share copies, its own mask, fresh flag and c~ positions), Public-Input,
    # host file, inputs, memory dumps and logs, so that two batches never touch one file.

    BATCH_OWN = ("Programs", "Player-Data", "Persistence", "logs")
    KEY_SHARES = "Persistence/Transactions-*P{p}.data"

    def batch_work(self, epoch, batch):
        if batch == 0:
            return self.work(epoch)
        return self.epoch_dir(epoch) / f"mp-spdz-batch-{int(batch)}"

    def make_batch_work(self, epoch, batch):
        """Batch j's directory, its links refreshed from batch 0's (certificates installed since)."""
        work, own = self.work(epoch), self.batch_work(epoch, batch)
        for rel in ("Programs/Public-Input", "Player-Data", "Persistence", "logs"):
            (own / rel).mkdir(parents=True, exist_ok=True)
        for entry in work.iterdir():
            if entry.name not in self.BATCH_OWN and not (own / entry.name).is_symlink():
                (own / entry.name).symlink_to(entry)
        for entry in (work / "Programs").iterdir():
            if entry.name != "Public-Input" and not (own / "Programs" / entry.name).is_symlink():
                (own / "Programs" / entry.name).symlink_to(entry)
        data = own / "Player-Data"
        for link in data.iterdir():
            if link.is_symlink():
                link.unlink()
        for entry in (work / "Player-Data").iterdir():
            # certificates, TLS keys and their hash links; never inputs, memory dumps or the host file
            if entry.name.startswith(("Input-", "Memory-")) or entry.name == pathlib.Path(IP_FILE).name:
                continue
            if not (data / entry.name).exists():
                (data / entry.name).symlink_to(entry)
        return own

    def copy_key_shares(self, epoch):
        """After keygen: every batch j >= 1 gets its own copy of this member's key shares (MP-SPDZ
        persistence holds no mask yet), so batches never share a mask or a fresh flag."""
        work = self.work(epoch)
        for batch in range(1, self.batches):
            own = self.make_batch_work(epoch, batch)
            for p in self.parties:
                for f in work.glob(self.KEY_SHARES.format(p=p)):
                    if f.is_file() and not f.is_symlink():
                        shutil.copyfile(f, own / "Persistence" / f.name)

    def check_key_copies(self, epoch):
        for batch in range(1, self.batches):
            own = self.batch_work(epoch, batch)
            for p in self.parties:
                if not list(own.glob(self.KEY_SHARES.format(p=p))):
                    raise Refused(f"batch {batch} has no copy of party {p}'s key shares: they are copied "
                                  f"at keygen, so an epoch keyed with fewer batches signs with those")

    def name(self, phase, mode="random"):
        theta_args = [] if self.theta == "parity" else [self.theta]
        if self.parallel > 1:
            theta_args = [self.theta, str(self.parallel)]
        return "-".join([RCS.PROGRAM, phase, str(self.n), mode, "0", *theta_args]), theta_args

    # --- commands ---------------------------------------------------------------

    def derive_session(self, epoch):
        """This member's own view of the session (P2-SIG): seats, roster addresses and keys, ports."""
        if self.roster is None:
            raise Refused("deriving the session needs a pinned roster")
        return SESSION.derive_session(self.allocation, self.roster, self.cfg["chain_id"],
                                      (int(self.cfg["port_min"]), int(self.cfg["port_max"])))

    def check_ports(self):
        """Refused unless the party port range is valid and below every ephemeral port. Checked by
        enroll and run only, so scrub still works on a member whose range went bad."""
        lo, hi = int(self.cfg["port_min"]), int(self.cfg["port_max"])
        if not 1024 <= lo <= hi:
            raise Refused(f"port range {lo}..{hi} is invalid")
        # gate24 lost a request to "Address already in use": an outgoing connection held a port
        # in the party range. Party ports must stay out of the ephemeral range.
        if hi >= EPHEMERAL_LOW:
            raise Refused(f"port_max {hi} reaches the ephemeral range (>= {EPHEMERAL_LOW})")
        eph = local_ephemeral_range()
        if eph is not None and lo <= eph[1] and eph[0] <= hi:
            raise Refused(f"ports {lo}..{hi} overlap this host's ephemeral range {eph[0]}..{eph[1]}")
        return lo, hi

    def enroll(self, req):
        lo, hi = self.check_ports()
        state = self.load(req["epoch"])
        if state["stage"] != "new":
            raise Refused(f"epoch {state['epoch']} is already enrolled (stage {state['stage']})")
        if self.finality == "dytallix":
            # P2-R66: the committee's seats come from chain state at the boundary height the
            # request names; this member's configured allocation must be exactly that one
            # (party numbering included). Checkpoints compare against it (stale seats).
            vector = self.seat_vector_at(request_uint(req, "seats_height"))
            configured = [len(a) for a in self.allocation]
            if [count for _, count in vector["seats"]] != configured or vector["parties"] != self.parties:
                raise Refused(f"the seat vector at {vector['height']} ({[c for _, c in vector['seats']]}, "
                              f"parties {vector['parties']}) is not this member's configured allocation "
                              f"({configured}, parties {self.parties})")
            state["seat_vector"] = vector
            # Rule admit: this MPC epoch sets up the key for one index, the one the chain
            # schedules next, with runs left for it across every MPC epoch (the ledger)
            index = self.key_index_of(vector["height"])
            with self.ledger() as ledger:
                entry = self.admit_key_index(ledger, index)
                entry["mpc_epochs"] = sorted(set(entry["mpc_epochs"]) | {state["epoch"]})
            state["key_index"] = index
        work = self.make_work(req["epoch"])
        certs = {}
        for p in self.parties:
            pem, key = work / "Player-Data" / f"P{p}.pem", work / "Player-Data" / f"P{p}.key"
            if not pem.exists():
                # CA:FALSE: a party certificate is a trust anchor in every peer's Player-Data, so it
                # must not be able to issue a certificate for another party's name
                subprocess.run([OPENSSL, "req", "-newkey", "ML-DSA-65", "-nodes", "-x509",
                                "-days", "30", "-out", str(pem), "-keyout", str(key),
                                "-subj", f"/CN=P{p}", "-addext", "basicConstraints=critical,CA:FALSE",
                                "-addext", f"subjectAltName=DNS:P{p}"],
                               check=True, capture_output=True)
                key.chmod(0o600)
            certs[str(p)] = pem.read_text()
        state["stage"] = "enrolled"
        state["seat_bound"] = self.seat_bound()
        self.save(state)
        extra = {"batches": self.batches} if self.batches > 1 else {}
        extra["seat_bound"] = state["seat_bound"]
        if self.roster is not None:
            fps = {p: fingerprint(c) for p, c in certs.items()}
            extra["statement_sig"] = SESSION.sign_statement(self.roster_key, SESSION.statement(
                self.cfg["chain_id"], req["epoch"], self.index, self.parties, self.cfg["address"], fps))
        return {**extra, "validator_index": self.index, "parties": self.parties, "n": self.n,
                "address": self.cfg["address"], "certs": certs, "protocol": self.protocol,
                "certificate_version": self.version,
                "theta": self.theta, "parallel": self.parallel, "ports": [lo, hi],
                "fingerprints": {p: fingerprint(c) for p, c in certs.items()}}

    def seat_bound(self):
        """G6, Lemma seats: the bound this committee relies on, logged at enroll. With floor
        apportionment, 3 wt(C) <= W and S > 3N, corrupt seats are at most ceil(T/2) - 1 of the
        T assigned. guaranteed is false only where require_floor_guarantee was turned off."""
        S, N, T = int(self.cfg["seats"]), len(self.allocation), self.n
        return {"rule": "floor", "seats": S, "validators": N, "assigned": T,
                "max_corrupt_seats": (T + 1) // 2 - 1, "guaranteed": S > 3 * N,
                "premise": "corrupt stake at most W/3"}

    def install_manifest(self, req):
        state = self.load(req["epoch"])
        if state["stage"] != "enrolled":
            raise Refused(f"install-manifest needs stage enrolled, not {state['stage']}")
        manifest = req["manifest"]
        if manifest.get("n") != self.n:
            raise Refused(f"manifest has {manifest.get('n')} seats; this member computes {self.n}")
        seen = []
        work = self.work(req["epoch"])
        pinned = self.cfg.get("peer_fingerprints") or {}
        for entry in manifest["members"]:
            v = int(entry["validator_index"])
            if not 0 <= v < len(self.allocation) or entry["parties"] != self.allocation[v]:
                raise Refused(f"manifest gives validator {v} parties {entry['parties']}, "
                              f"the floor rule gives {self.allocation[v] if 0 <= v < len(self.allocation) else None}")
            if set(entry["certs"]) != {str(p) for p in entry["parties"]}:
                raise Refused(f"validator {v}: certificates do not match its parties")
            if self.roster is not None:
                address, roster_pk = self.roster[v]
                if entry["address"] != address:
                    raise Refused(f"validator {v}: address {entry['address']} is not the roster's {address}")
                if "statement_sig" not in entry:
                    raise Refused(f"validator {v}: no roster statement for its certificates")
                for p in entry["parties"]:
                    problem = party_certificate_problem(entry["certs"][str(p)], p)
                    if problem:
                        raise Refused(f"validator {v}: certificate P{p} {problem}")
                fps = {str(p): fingerprint(entry["certs"][str(p)]) for p in entry["parties"]}
                message = SESSION.statement(self.cfg["chain_id"], req["epoch"], v, entry["parties"],
                                            entry["address"], fps)
                if not SESSION.verify_statement(roster_pk, message, entry["statement_sig"]):
                    raise Refused(f"validator {v}: statement does not verify under its roster key")
            for p in entry["parties"]:
                pem = entry["certs"][str(p)]
                if v == self.index:
                    if pem != (work / "Player-Data" / f"P{p}.pem").read_text():
                        raise Refused(f"the manifest replaces this member's own certificate P{p}")
                elif str(p) in pinned and fingerprint(pem) != pinned[str(p)]:
                    raise Refused(f"certificate P{p} does not match its pinned fingerprint")
            seen += entry["parties"]
        if sorted(seen) != list(range(self.n)):
            raise Refused("the manifest must place parties 0..n-1 once each")
        for entry in manifest["members"]:
            if int(entry["validator_index"]) == self.index:
                continue
            for p in entry["parties"]:
                (work / "Player-Data" / f"P{p}.pem").write_text(entry["certs"][str(p)])
        HOSTS.Host(work).rehash()
        address_of = {p: e["address"] for e in manifest["members"] for p in e["parties"]}
        state.update({"stage": "installed", "addresses": [address_of[p] for p in range(self.n)],
                      "manifest_sha256": hashlib.sha256(canonical(manifest)).hexdigest()})
        self.save(state)
        return {"manifest_sha256": state["manifest_sha256"],
                "peers_pinned": all(str(p) in pinned for p in range(self.n) if p not in self.parties)}

    def prepare(self, req):
        """Compile the requested phases from this member's own checkout; report hashes."""
        state = self.load(req["epoch"])
        work = self.work(req["epoch"])
        public = work / "Programs" / "Public-Input" / "mldsa65_committee_public.json"
        phases = list(req["phases"])
        if any(p in ("keygen", "a", "b") for p in phases):
            if "rho" not in state:
                raise Refused("keygen, a and b are compiled with A, which needs the coin first")
            public.write_text(json.dumps({"a_hat": R.expand_a(bytes.fromhex(state["rho"]))}))
        elif phases != ["coin"]:
            raise Refused(f"unknown phases {phases}")
        if state["stage"] not in ("installed", "coined", "keyed"):
            raise Refused(f"prepare needs the manifest installed (stage {state['stage']})")
        (work / "Programs" / "Source" / RCS.SOURCE.name).write_bytes(RCS.SOURCE.read_bytes())
        hashes = {}
        for phase in phases:
            prog, theta_args = self.name(phase)
            mixed = ["-X"] if self.theta == "binary" and phase == "a" else []
            argv = [sys.executable, "compile.py", "-M", *mixed, "-P", str(R.Q), RCS.PROGRAM, phase,
                    str(self.n), "random", "0", *theta_args]
            stamp = hashlib.sha256(RCS.SOURCE.read_bytes() + (public.read_bytes() if public.exists() else b"")
                                   + " ".join(argv[2:]).encode()).hexdigest()
            stamp_file = work / "Programs" / "Schedules" / f"{prog}.stamp"
            if self.cfg.get("precompiled") and not (stamp_file.exists() and stamp_file.read_text() == stamp):
                self.take_precompiled(work, prog, stamp)
            if not (stamp_file.exists() and stamp_file.read_text() == stamp):
                stamp_file.unlink(missing_ok=True)
                # a fixed hash seed: the compiler writes some option sets in set order
                subprocess.run(argv, cwd=work, check=True, capture_output=True, text=True,
                               env={**os.environ, "PYTHONHASHSEED": "0"})
                stamp_file.write_text(stamp)
            hashes[prog] = program_hash(work, prog)
            if self.finality == "dytallix" and self.cfg.get("precompiled"):
                # P2-R75: run another host's program only on attestations from > 1/2 of the seats
                self.verify_attested(state, prog, hashes[prog], req.get("attestations"))
        state.setdefault("compiled", {}).update(hashes)
        self.save(state)
        reply = {"programs": hashes}
        if self.cfg.get("precompiled"):
            reply["precompiled"] = True  # this member did not compile; it hashed another host's output
        elif self.finality == "dytallix":
            reply["attestations"] = self.attest_programs(state, hashes)
        return reply

    def attest_programs(self, state, hashes):
        """P2-R75: this member compiled these programs itself; it signs each hash with its roster
        key, bound to the chain, MPC epoch, program and rho, for members that do not compile."""
        return {"validator_address": self.cfg["validator_address"],
                "programs": {prog: {"hash": digest, "signature": SESSION.sign_statement(
                    self.roster_key, SESSION.program_statement(self.cfg["chain_id"], state["epoch"], prog,
                                                               state.get("rho"), digest))}
                             for prog, digest in hashes.items()}}

    def verify_attested(self, state, prog, digest, attestations):
        """P2-R75: Refused unless roster-key attestations of `digest` for `prog` come from members
        holding more than half of this committee's seats (its stored seat vector). The MPC
        tolerates t corrupt of n = 2t + 1 seats (honest majority), so more than t seats contain an
        honest attester and the program is what an honest member compiles (route note P9; the
        earlier > 1/3 rule assumed chain-level BFT corruption, which the committee does not).
        Any valid attestation of another hash, or a malformed, duplicate,
        unseated, unpinned or unverifiable one, refuses."""
        if not isinstance(attestations, list) or not attestations:
            raise Refused(f"precompiled {prog}: no attestations (P2-R75)")
        seats = dict(state["seat_vector"]["seats"])
        n = sum(seats.values())
        signed, seen = 0, set()
        for att in attestations:
            entry = att.get("programs", {}).get(prog) if isinstance(att, dict) and isinstance(
                att.get("programs"), dict) else None
            if not isinstance(att, dict) or not isinstance(att.get("validator_address"), str) \
                    or not isinstance(entry, dict) or not isinstance(entry.get("hash"), str) \
                    or not isinstance(entry.get("signature"), str):
                raise Refused(f"precompiled {prog}: malformed attestation {str(att)[:80]}")
            address = att["validator_address"].upper()
            if address in seen:
                raise Refused(f"precompiled {prog}: {address} attests twice")
            seen.add(address)
            if not seats.get(address):
                raise Refused(f"precompiled {prog}: attester {address} holds no seat in this committee")
            key = self.roster_addresses.get(address)
            message = SESSION.program_statement(self.cfg["chain_id"], state["epoch"], prog, state.get("rho"),
                                                entry["hash"])
            if key is None or not SESSION.verify_statement(key, message, entry["signature"]):
                raise Refused(f"precompiled {prog}: {address}'s attestation does not verify")
            if entry["hash"] != digest:
                raise Refused(f"precompiled {prog}: {address} attests a different hash than this member computed")
            signed += seats[address]
        if not 2 * signed > n:
            raise Refused(f"precompiled {prog}: attestations hold {signed} of {n} seats; more than half needed")

    def take_precompiled(self, work, prog, stamp):
        """DEVELOPMENT ONLY, for members on hosts too small to compile (config "precompiled":
        DIR). Waits for another member's compiled program with the same stamp (same source,
        public input and compiler arguments) to appear in DIR, and copies it into this epoch's
        work directory. The member still hashes what it will run, and the coordinator still
        refuses unless every member's hash agrees; but this member trusts that the files match
        the stamp instead of producing them itself."""
        src = self.path("precompiled")
        deadline = time.time() + float(self.cfg.get("precompiled_wait", 3600))
        while not ((src / f"{prog}.stamp").exists() and (src / f"{prog}.stamp").read_text() == stamp):
            if time.time() > deadline:
                raise Refused(f"no precompiled {prog} with the expected stamp in {src}")
            time.sleep(2)
        sched, code = work / "Programs" / "Schedules", work / "Programs" / "Bytecode"
        sched.mkdir(parents=True, exist_ok=True)
        code.mkdir(parents=True, exist_ok=True)
        for f in code.glob(f"{prog}-*.bc"):
            f.unlink()
        try:
            shutil.copyfile(src / f"{prog}.sch", sched / f"{prog}.sch")
            for f in sorted(src.glob(f"{prog}-*.bc")):
                shutil.copyfile(f, code / f.name)
        except OSError as e:
            # no stamp on a partial copy: the next prepare copies or compiles again
            (sched / f"{prog}.stamp").unlink(missing_ok=True)
            raise Refused(f"precompiled {prog} could not be copied: {e}")
        (sched / f"{prog}.stamp").write_text(stamp)

    def check(self, req):
        """The member's own finality check; on success it stores mu for the request."""
        state = self.load(req["epoch"])
        if state["stage"] != "keyed":
            raise Refused(f"check needs the epoch key (stage {state['stage']})")
        rid, request = str(req["request_id"]), req["request"]
        key = self.key(state)
        pk = key["public_key"].hex()
        if self.finality == "dytallix":
            if not isinstance(request, dict):
                raise Refused("the request is not a JSON object")
            kind = request.get("type")
            if kind == "rotation":
                return self.check_rotation(state, key, rid, request)
            if kind != "checkpoint":
                raise Refused(f"{kind!r} requests are not signed under dytallix finality")
            epoch, height = request_uint(request, "epoch"), request_uint(request, "height")
            self.refuse_after_rotation(state, epoch)
            # P2-R70: a daemon's own request names only the epoch and height; the member signs
            # what it derives from its own node (as always); members that derive differently
            # make the MPC abort on their mu mismatch
            self_derived = request.get("self_derived", False)
            if not isinstance(self_derived, bool):
                raise Refused(f"the request's self_derived {self_derived!r} is not a boolean")
            if self_derived:
                present = [f for f in ("block_hash", "digest", "message") if f in request]
                if present:
                    raise Refused(f"a self-derived request carries no {present[0]}: the member derives it")
            for field in ("block_hash", "digest", "message"):
                if not self_derived and (field in request or field != "message") \
                        and not isinstance(request.get(field), str):
                    raise Refused(f"the request's {field} is not a hex string")
            if state.get("last_height") is not None and height <= state["last_height"]:
                raise Refused(f"height {height} is not above {state['last_height']}")
            derived = self.dytallix_message(state, key, request, epoch, height)
            message = bytes.fromhex(derived["message"])
            # what submit rebuilds the certificate from: this member's own derivation, digest = R
            fields = {"vote_root": derived["vote_root"],
                      "tower": {"epoch": epoch, "height": height, "block_hash": derived["block_hash"],
                                "digest": derived["vote_root"]}}
            return self.store_check(state, key, rid, kind, request, height, message, fields)
        kind = request["type"]
        set_hash = self.validator_set_hash()
        if kind == "checkpoint":
            height = int(request["height"])
            if state.get("last_height") is not None and height <= state["last_height"]:
                raise Refused(f"height {height} is not above {state['last_height']}")
            fields = {"chain_id": self.cfg["chain_id"], "epoch": state["epoch"], "height": height,
                      "block_hash": request["block_hash"], "validator_set_hash": set_hash}
            if self.version == 2:
                # the member's own vote root, from the votes it checks itself; the message it
                # signs commits to it
                fields["vote_root"] = self.vote_root(state, fields, request)
            message = self.cli_hex(["message", *RCS.checkpoint_cli_args(fields, pk)])
        elif kind == "rotation":
            fields = {"chain_id": self.cfg["chain_id"], "from_epoch": state["epoch"],
                      "new_public_key": request["new_public_key"],
                      "new_validator_set_hash": request["new_validator_set_hash"]}
            message = self.cli_hex(["rotation-message", *RCS.rotation_cli_args(fields, pk)])
        else:
            raise Refused(f"unknown request type {kind!r}")
        if not (self.version == 2 and kind == "checkpoint"):  # version 2 checked its votes above
            self.verify_finality(state, kind, message, request, set_hash)
        return self.store_check(state, key, rid, kind, request,
                                height if kind == "checkpoint" else None, message, fields)

    def store_check(self, state, key, rid, kind, request, height, message, fields):
        """mu for a checked message, stored for the request's phase a."""
        test = self.cfg.get("test", {})
        if test.get("equivocate") or (kind == "checkpoint" and height in test.get("equivocate_heights", [])):
            message = message + b"!"  # test only: this member saw a different message
        mu = R.message_representative(key["tr"], message)
        if state.get("pending", {}).get("request_id") == rid:
            # a re-check after an aborted try: that try's phase a is abandoned. The MPC's own
            # one-shot flag still stops its mask from reaching a phase b.
            del state["pending"]
        state.setdefault("requests", {})[rid] = {
            "type": kind, "height": request.get("height"), "message": message.hex(),
            "mu": mu.hex(), "signed": False,  # attempts are counted per mu in state["budget"]
            **{k: fields[k] for k in ("tower", "rotation") if k in fields}}
        self.save(state)
        return {"message": message.hex(), "vote_root": fields.get("vote_root")}

    # --- dytallix finality --------------------------------------------------------

    def dytallix_message(self, state, key, request, epoch, height):
        """The tower certificate message for the request's epoch, derived from this member's
        own node only, or Refused. The request is compared with what the member derives;
        nothing in it is used to build the message.

        Reads, from the configured "rpc": status (chain id, head), /tower/status (epoch
        length, last certified epoch, frozen), /tower/keys (the key schedule: which key
        certifies this epoch, and whether it is in force), block?height=h,
        block?height=h+1, block?height=h+2 and validators?height=h and h+1 (100 per page,
        every page). The message itself comes from `latagg-checkpoint dytallix-message`,
        i.e. certificate_for: header h hashes to block_hash, the served set to its
        ValidatorsHash, the commit to header h+1's LastCommitHash, more than 2/3 of the
        power signed, and every signature verifies; block h+2's LastCommit does the same
        for header h+1 under the set header h names next (P2-R69). The raw node bodies of a matching request are kept under the epoch's
        votes/height-h/ for openings and accountability; a refused attempt keeps nothing."""
        try:
            return self.derive_from_node(state, key, request, epoch, height)
        except (KeyError, IndexError, TypeError, ValueError, AttributeError,
                RecursionError) as e:
            # any node reply that is not the shape CometBFT serves (RecursionError: JSON
            # nested past the parser's depth)
            raise Refused(f"malformed node reply: {type(e).__name__}: {e}") from e

    def derive_from_node(self, state, key, request, epoch, height):
        chain_id = self.cfg["chain_id"]
        status = self.rpc("status")
        if status["node_info"]["network"] != chain_id:
            raise Refused(f"the node is on chain {status['node_info']['network']!r}, not {chain_id!r}")
        tower = self.tower_status()
        if tower.get("frozen"):
            raise Refused("the tower is frozen")
        length = tower["epoch_length"]
        if not is_uint(length) or length != self.epoch_length:
            raise Refused(f"the chain's epoch length {length!r} is not this member's pinned "
                          f"{self.epoch_length}")
        if height != epoch * length:
            raise Refused(f"height {height} is not epoch {epoch}'s height {epoch * length}")
        if epoch == 0:
            raise Refused("epoch 0 has no certificate")
        last = tower.get("last_certified_epoch")
        if last is not None and not is_uint(last):
            raise Refused(f"/tower/status: last_certified_epoch {last!r} is not an integer")
        if last is not None and epoch <= last:
            raise Refused(f"epoch {epoch} is already certified (last certified epoch {last})")
        self.check_key_schedule(epoch, hashlib.sha3_256(key["public_key"]).hexdigest())
        stored = state.get("seat_vector")
        if not isinstance(stored, dict):
            raise Refused("this committee has no seat vector from chain state (enroll with seats_height)")
        # boundary h as capture kept it once final (the node may have pruned it since), else
        # from the node now; dytallix-message checks the bodies either way
        kept = self.captured(state["epoch"], height)
        validators = kept["validators"] if kept is not None else self.validators_at(height)
        if self.seat_vector_at(height, validators)["seats"] != stored["seats"]:
            raise Refused(f"stale seats: the seat vector at {height} differs from this committee's, "
                          f"fixed at height {stored['height']}; certification pauses until a handover")
        head = int(status["sync_info"]["latest_block_height"])
        if head < height + 2:
            raise Refused(f"the node is at height {head}; block {height} is final for a "
                          f"certificate only at h+2 = {height + 2}")
        files = kept if kept is not None else self.boundary_from_node(height, validators)
        votes = self.epoch_dir(state["epoch"]) / "votes"
        votes.mkdir(parents=True, exist_ok=True)
        work = pathlib.Path(tempfile.mkdtemp(prefix=f".height-{height}-", dir=votes))
        try:
            derived = self.derive_and_compare(work, files, chain_id, epoch, height, request)
            kept = votes / f"height-{height}"
            if kept.exists():
                shutil.rmtree(kept)  # a re-check after an aborted try
            work.rename(kept)
        finally:
            if work.exists():
                shutil.rmtree(work)
        return derived

    BOUNDARY = ("header", "block", "validators", "next-block", "next-validators")

    def boundary_from_node(self, height, validators=None):
        """The node bodies a tower certificate at h is derived from: blocks h, h+1, h+2 and
        the validator sets at h (unless given, as read already) and h+1 (P2-R69)."""
        return {"header": self.rpc_raw("block", height=height),
                "block": self.rpc_raw("block", height=height + 1),
                "validators": validators if validators is not None else self.validators_at(height),
                # P2-R69: block h+2's LastCommit authenticates header h+1
                "next-block": self.rpc_raw("block", height=height + 2),
                "next-validators": self.validators_at(height + 1)}

    def captured(self, epoch, height):
        """The bodies capture kept for boundary h, or None."""
        kept = self.epoch_dir(epoch) / "boundaries" / f"height-{height}"
        paths = {name: kept / f"{name}.json" for name in self.BOUNDARY}
        if not all(p.is_file() for p in paths.values()):
            return None
        return {name: p.read_bytes() for name, p in paths.items()}

    def capture(self, req):
        """Keep boundary h's node bodies ({"epoch", "height": h}) as soon as h is final (the
        node at h + 2), so the check of h does not depend on the node still serving them when
        an attempt loop gets to it: a pruning node drops them behind its horizon, and a daemon
        whose attempt for the previous epoch overran would otherwise find them gone (the
        scheduling gap; devnets ran with --archive for it). Kept under boundaries/height-h
        (written to a temporary directory, synced, then renamed), never in state.json, which
        a running phase rewrites from the copy it loaded. Nothing is trusted from them that was
        not before: they are what this member's own node served, and check derives the
        message from them through dytallix-message as from the node, while status, the tower
        status and the key schedule are still read live. Returns {"height", "captured"}
        (False: kept already, nothing read)."""
        epoch, height = req["epoch"], req["height"]
        if not is_uint(height):
            raise Refused(f"capture height {height!r} is not an integer")
        if self.captured(epoch, height) is not None:
            return {"height": height, "captured": False}
        head = self.head()
        if head < height + 2:
            raise Refused(f"the node is at height {head}; block {height} is final for a "
                          f"certificate only at h+2 = {height + 2}")
        files = self.boundary_from_node(height)
        root = self.epoch_dir(epoch) / "boundaries"
        root.mkdir(parents=True, exist_ok=True)
        work = pathlib.Path(tempfile.mkdtemp(prefix=f".height-{height}-", dir=root))
        try:
            for name, body in files.items():
                with open(work / f"{name}.json", "wb") as fh:
                    fh.write(body)
                    fh.flush()
                    os.fsync(fh.fileno())
            kept = root / f"height-{height}"
            if kept.exists():
                shutil.rmtree(kept)  # an incomplete earlier capture
            work.rename(kept)
            fd = os.open(root, os.O_RDONLY)
            try:
                os.fsync(fd)
            finally:
                os.close(fd)
        finally:
            if work.exists():
                shutil.rmtree(work)
        return {"height": height, "captured": True}

    def derive_and_compare(self, work, files, chain_id, epoch, height, request):
        """Run dytallix-message over the node bodies in `work`; Refused unless the request's
        block_hash, digest and (if present) message equal what it derives."""
        for name, body in files.items():
            (work / f"{name}.json").write_bytes(body)
        argv = [str(self.cli), "dytallix-message", "--chain-id", chain_id, "--epoch", str(epoch),
                "--height", str(height)]
        for name in files:
            argv += [f"--{name}", str(work / f"{name}.json")]
        out = subprocess.run(argv, capture_output=True, text=True)
        try:
            derived = json.loads(out.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            derived = {}
        if out.returncode != 0 or derived.get("valid") is not True:
            raise Refused(f"dytallix-message refused the node's data: "
                          f"{derived.get('error') or out.stderr.strip()[-300:]}")
        for field, mine in (("block_hash", "block_hash"), ("digest", "vote_root"),
                            ("message", "message")):
            if request.get("self_derived") is True:
                break  # nothing to compare: the request carries none of them (checked in check)
            if field in request or field != "message":
                if str(request.get(field, "")).lower() != derived[mine]:
                    raise Refused(f"the request's {field} {request.get(field)} is not the "
                                  f"{mine} this member derives, {derived[mine]}")
        return derived

    def check_rotation(self, state, key, rid, request):
        """A dytallix committee-rotation/v1 request {"type": "rotation", "effective_epoch",
        "new_public_key", "incoming_epoch"}, signed by this state's (outgoing) key. Refused
        unless rotation_key_source is "own-keygen" and the new key is this member's own key
        from MPC epoch incoming_epoch's finished keygen (P2-R39, P2-R40); this key has not
        signed or checked another rotation (one per outgoing key); and its own node says
        what admit_rotation will (rotation_from_node). The message comes from
        `latagg-checkpoint dytallix-rotation-message`. A refusal writes nothing."""
        source = self.cfg.get("rotation_key_source")
        if source not in ROTATION_KEY_SOURCES:
            raise Refused('rotation needs rotation_key_source "own-keygen" (P2-R39) or '
                          '"incoming-quorum" (P2-R67) in this member\'s configuration')
        if state.get("rotated") or state.get("rotation_signed"):
            raise Refused("this key has already signed its rotation")
        effective = request_uint(request, "effective_epoch")
        new_hex = request.get("new_public_key")
        if not isinstance(new_hex, str) or not re.fullmatch(r"[0-9a-fA-F]{%d}" % (2 * PUBLIC_KEY_BYTES), new_hex):
            raise Refused(f"the request's new_public_key is not {PUBLIC_KEY_BYTES:,} bytes of hex")
        new_key = bytes.fromhex(new_hex)
        incoming_state = None
        if source == "incoming-quorum":
            self.check_incoming_quorum(request, effective, new_key)
        else:
            incoming_state = self.check_own_incoming_key(state, request, new_key)
        # one rotation per outgoing key, whatever the epoch (T6/T8 spec step 4). The record is
        # kept from the first successful CHECK, not from signing: once a rotation is checked,
        # this key refuses any other one, even if the first is never signed. An operator who
        # needs a different rotation from this key re-anchors (Task 8b).
        record = {"effective_epoch": effective, "new_public_key": new_key.hex()}
        first = state.get("rotation")
        if first is not None and first != record:
            raise Refused(f"this key already checked a rotation to key "
                          f"{hashlib.sha3_256(bytes.fromhex(first['new_public_key'])).hexdigest()[:16]}.. "
                          f"at epoch {first['effective_epoch']}; it signs one rotation only")
        try:
            self.rotation_from_node(key["public_key"], new_key, effective)
        except (KeyError, IndexError, TypeError, ValueError, AttributeError, RecursionError) as e:
            raise Refused(f"malformed node reply: {type(e).__name__}: {e}") from e
        if incoming_state is not None:
            # Rule rot (W_adm = 1): only to a key adopted in a run for exactly this index.
            # committee-rotation/v1 names the index, not the run id: the run id is checked
            # here and carried on the wire by committee-rotation/v2 (src/pos).
            index = incoming_state.get("key_index")
            if index != effective:
                raise Refused(f"the new key was set up for index {index}, not effective epoch {effective}")
            if not incoming_state.get("key_setup", {}).get("run_id"):
                raise Refused("the new key has no recorded run id: its keygen predates the ledger")
        out = subprocess.run([str(self.cli), "dytallix-rotation-message", "--chain-id", self.cfg["chain_id"],
                              "--effective-epoch", str(effective), "--new-key", new_key.hex()],
                             capture_output=True, text=True)
        try:
            built = json.loads(out.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            built = {}
        if out.returncode != 0 or built.get("valid") is not True:
            raise Refused(f"dytallix-rotation-message refused: {built.get('error') or out.stderr.strip()[-300:]}")
        state["rotation"] = record
        return self.store_check(state, key, rid, "rotation", request, None,
                                bytes.fromhex(built["message"]), {"rotation": record})

    def check_own_incoming_key(self, state, request, new_key):
        """P2-R39/P2-R40: the new key is this member's own key from the incoming keygen."""
        incoming = request_uint(request, "incoming_epoch")
        if incoming == state["epoch"]:
            raise Refused(f"incoming MPC epoch {incoming} is the signing epoch")
        if incoming < state["epoch"]:
            raise Refused(f"incoming MPC epoch {incoming} is before the signing epoch {state['epoch']}")
        if not (self.epoch_dir(incoming) / "state.json").is_file():
            raise Refused(f"incoming MPC epoch {incoming} has no state on this member")
        incoming_state = self.load(incoming)
        if incoming_state["stage"] != "keyed":
            raise Refused(f"incoming MPC epoch {incoming}'s keygen has not finished "
                          f"(stage {incoming_state['stage']})")
        if self.key(incoming_state)["public_key"] != new_key:
            raise Refused(f"the new key is not this member's own incoming key from MPC epoch {incoming}")
        return incoming_state

    def check_incoming_quorum(self, request, effective, new_key):
        """P2-R67 (D6-1 option 2, B-6): the new key comes with roster-key signatures over
        SESSION.incoming_authorisation from incoming validators holding more than 2/3 of the
        incoming seats at seats_height (a tower boundary), read from this member's own node.
        Any malformed, duplicate, unseated, unpinned or unverifiable signer refuses it all."""
        height = request_uint(request, "seats_height")
        if height % self.epoch_length:
            raise Refused(f"seats_height {height} is not a tower epoch boundary (epoch length "
                          f"{self.epoch_length})")
        # the incoming seats are those at the new key's first epoch (P2-R68), nowhere else: an
        # older boundary could give colluding validators a quorum they don't hold at e * E. The
        # signature binds effective_epoch, and E is pinned, so this binds the height too.
        if height != effective * self.epoch_length:
            raise Refused(f"seats_height {height} is not effective_epoch {effective} * epoch length "
                          f"{self.epoch_length}")
        auths = request.get("incoming_authorisations")
        if not isinstance(auths, list) or not auths:
            raise Refused("the request's incoming_authorisations is not a non-empty list")
        seats = dict(self.seats_at(height)["seats"])
        n = sum(seats.values())
        message = SESSION.incoming_authorisation(self.cfg["chain_id"], effective, new_key)
        signed, seen = 0, set()
        for auth in auths:
            if not isinstance(auth, dict) or not isinstance(auth.get("validator_address"), str) \
                    or not isinstance(auth.get("signature"), str):
                raise Refused(f"malformed incoming authorisation {str(auth)[:80]}")
            address = auth["validator_address"].upper()
            if address in seen:
                raise Refused(f"incoming validator {address} signs twice")
            seen.add(address)
            if not seats.get(address):
                raise Refused(f"incoming validator {address} holds no seat in the incoming map at {height}")
            key = self.roster_addresses.get(address)
            if key is None:
                raise Refused(f"incoming validator {address} has no roster key pinned by address")
            if not SESSION.verify_statement(key, message, auth["signature"]):
                raise Refused(f"incoming validator {address}'s authorisation does not verify")
            signed += seats[address]
        if not 3 * signed > 2 * n:
            raise Refused(f"incoming authorisations hold {signed} of {n} seats; a quorum needs more than 2/3")

    def authorise(self, req):
        """Relay-free handover: this incoming member's own P2-R67 authorisation of the new
        committee key, signed with its roster key over SESSION.incoming_authorisation. Refused
        unless the key is this member's own key from epoch E's finished keygen, keyed for the
        seats at effective_epoch * E (stored at enroll, P2-R66), where this validator is seated.
        The outgoing members verify the quorum as before; nobody else holds this roster key."""
        if self.finality != "dytallix":
            raise Refused("incoming authorisations are a dytallix handover's")
        state = self.load(req["epoch"])
        if state["stage"] != "keyed":
            raise Refused(f"authorise needs this member's finished keygen (stage {state['stage']})")
        effective = request_uint(req, "effective_epoch")
        new_hex = req.get("new_public_key")
        if not isinstance(new_hex, str) or not re.fullmatch(r"[0-9a-fA-F]{%d}" % (2 * PUBLIC_KEY_BYTES), new_hex):
            raise Refused(f"the request's new_public_key is not {PUBLIC_KEY_BYTES:,} bytes of hex")
        new_key = bytes.fromhex(new_hex)
        if self.key(state)["public_key"] != new_key:
            raise Refused(f"the new key is not this member's own key from MPC epoch {state['epoch']}")
        vector = state.get("seat_vector") or {}
        if vector.get("height") != effective * self.epoch_length:
            raise Refused(f"this key was keyed for the seats at {vector.get('height')}, not at effective_epoch "
                          f"{effective} * epoch length {self.epoch_length}")
        # Rule rot on the incoming-quorum path: a key set up in a run for exactly this index
        if state.get("key_index") != effective:
            raise Refused(f"this key was set up for index {state.get('key_index')}, not effective epoch {effective}")
        if not state.get("key_setup", {}).get("run_id"):
            raise Refused("this key has no recorded run id: its keygen predates the ledger")
        address = str(self.cfg.get("validator_address", "")).upper()
        if not dict(vector.get("seats", [])).get(address):
            raise Refused(f"validator {address} holds no seat in the keyed seat vector")
        message = SESSION.incoming_authorisation(self.cfg["chain_id"], effective, new_key)
        return {"validator_address": address, "effective_epoch": effective, "new_public_key": new_key.hex(),
                "signature": SESSION.sign_statement(self.roster_key, message)}

    def authorise_rekey(self, req):
        """Rule rekey, provenance: this member's authorisation of its own committee's key for
        index e' (`effective_epoch`) as the key a re-key block anchors in place of a lost one.
        Signed with its roster key over SESSION.rekey_authorisation_message (chain, e', the run
        identifier of the run that set the key up, the key). The same checks as `authorise`:
        the key is this member's own from a finished keygen, set up for exactly index e' in a
        run with a recorded run id, keyed for e''s seats, where this validator holds a seat. An
        honest member therefore authorises only the key its own committee adopted for e'.
        Returns the block payload, with this validator's position in the stored seat table."""
        if self.finality != "dytallix":
            raise Refused("re-key authorisations are a dytallix committee's")
        state = self.load(req["epoch"])
        if state["stage"] != "keyed":
            raise Refused(f"authorise-rekey needs this member's finished keygen (stage {state['stage']})")
        effective = request_uint(req, "effective_epoch")
        new_hex = req.get("new_public_key")
        if not isinstance(new_hex, str) or not re.fullmatch(r"[0-9a-fA-F]{%d}" % (2 * PUBLIC_KEY_BYTES), new_hex):
            raise Refused(f"the request's new_public_key is not {PUBLIC_KEY_BYTES:,} bytes of hex")
        new_key = bytes.fromhex(new_hex)
        if self.key(state)["public_key"] != new_key:
            raise Refused(f"the new key is not this member's own key from MPC epoch {state['epoch']}")
        if state.get("key_index") != effective:
            raise Refused(f"this key was set up for index {state.get('key_index')}, not e' = {effective}")
        run_id = state.get("key_setup", {}).get("run_id")
        if not run_id:
            raise Refused("this key has no recorded run id: its keygen predates the ledger")
        vector = state.get("seat_vector") or {}
        if vector.get("height") != effective * self.epoch_length:
            raise Refused(f"this key was keyed for the seats at {vector.get('height')}, not at e' = "
                          f"{effective} * epoch length {self.epoch_length}")
        address = str(self.cfg.get("validator_address", "")).upper()
        holders = [str(a).upper() for a, _ in vector.get("seats", [])]
        if address not in holders or not dict(vector.get("seats", [])).get(address):
            raise Refused(f"validator {address} holds no seat in the keyed seat vector")
        statement = SESSION.rekey_authorisation_message(self.cfg["chain_id"], effective,
                                                        bytes.fromhex(run_id), new_key)
        signature = bytes.fromhex(SESSION.sign_statement(self.roster_key, statement))
        holder = holders.index(address)
        return {"validator_address": address, "effective_epoch": effective, "holder": holder,
                "run_id": run_id, "new_public_key": new_key.hex(),
                "payload": SESSION.rekey_authorisation_payload(statement, holder, signature).hex()}

    SETUP_STAGE = {"coin": "installed", "keygen": "coined"}

    def ready(self, req):
        """Relay-free keygen: this member's roster-signed "ready" item for a setup phase's
        attempt, once the phase's program is compiled here and the stage is the phase's. It names
        its own node's height; every member runs the phase at the first setup window after the
        latest ready item of all seat holders, and only with equal manifest and program hashes."""
        if self.finality != "dytallix":
            raise Refused("setup ready items are a dytallix handover's")
        phase = req.get("phase")
        if phase not in self.SETUP_STAGE:
            raise Refused(f"phase {phase!r} is not a setup phase (coin, keygen)")
        attempt = request_uint(req, "attempt")
        state = self.load(req["epoch"])
        if state["stage"] != self.SETUP_STAGE[phase]:
            raise Refused(f"{phase} is not next at stage {state['stage']}")
        prog, _ = self.name(phase)
        if prog not in state.get("compiled", {}):
            raise Refused(f"{prog} is not compiled here")
        item = {"chain_id": self.cfg["chain_id"], "epoch": state["epoch"],
                "seats_height": (state.get("seat_vector") or {}).get("height"),
                "validator_address": str(self.cfg.get("validator_address", "")).upper(), "phase": phase,
                "attempt": attempt, "height": int(self.rpc("status")["sync_info"]["latest_block_height"]),
                "manifest_sha256": state.get("manifest_sha256"), "program_hash": state["compiled"][prog]}
        return {**item, "signature": SESSION.sign_statement(self.roster_key, SESSION.ready_statement(item))}

    @staticmethod
    def refuse_after_rotation(state, tower_epoch):
        """P2-R48: after this key signed a rotation, it certifies only tower epochs before the
        rotation's effective_epoch; later ones belong to the new key."""
        if state.get("rotation_signed") and tower_epoch >= state["rotation"]["effective_epoch"]:
            raise Refused(f"tower epoch {tower_epoch} is at or after the signed rotation's effective "
                          f"epoch {state['rotation']['effective_epoch']}")

    def rotation_from_node(self, own_key, new_key, effective):
        """Refused unless this member's own node says admit_rotation (Plan 1
        tower_execution.rs) would admit the rotation, in its order: the chain's current key
        is own_key; the new key is neither the current nor the pending key (the chain also
        refuses any key that ever had a span, which /tower/keys does not show);
        floor < effective <= current_effective_epoch + max_key_age_epochs with
        floor = max(/tower/status last_certified_epoch or 0, current_effective_epoch), and no
        key pending; not frozen. /tower/keys floor_epoch (admit_conflict's re-anchor floor)
        is not used. No /tower/keys, no rotation (fail closed, as P2-R38)."""
        chain_id = self.cfg["chain_id"]
        status = self.rpc("status")
        if status["node_info"]["network"] != chain_id:
            raise Refused(f"the node is on chain {status['node_info']['network']!r}, not {chain_id!r}")
        tower = self.tower_status()
        keys = self.tower_keys()
        pending = keys["pending"]
        if pending is not None and not isinstance(pending, dict):
            raise Refused(f"/tower/keys: pending {pending!r} is not an object or null")
        last = tower["last_certified_epoch"]
        for name, value in (("current_effective_epoch", keys["current_effective_epoch"]),
                            ("max_key_age_epochs", keys["max_key_age_epochs"]),
                            ("pending effective_epoch", pending["effective_epoch"] if pending else 0),
                            ("last_certified_epoch", 0 if last is None else last)):
            if not is_uint(value):
                raise Refused(f"/tower/keys or /tower/status: {name} {value!r} is not an integer")
        current = keys["current_key_id_hex"].lower()  # key ids compared lowercase
        if current != hashlib.sha3_256(own_key).hexdigest():
            raise Refused(f"the chain's current committee key {current} is not this signing key")
        new_id = hashlib.sha3_256(new_key).hexdigest()
        if new_id == current:
            raise Refused("the new key is the chain's current key")
        if pending is not None and pending["key_id_hex"].lower() == new_id:
            raise Refused("the new key is the chain's pending key")
        if pending is not None:
            raise Refused(f"the chain already has a pending key {pending['key_id_hex']} from epoch "
                          f"{pending['effective_epoch']}")
        floor = max(last or 0, keys["current_effective_epoch"])
        ceiling = keys["current_effective_epoch"] + keys["max_key_age_epochs"]
        if effective <= floor:
            raise Refused(f"effective epoch {effective} is at or below the floor {floor} "
                          f"(last certified {last}, current key from {keys['current_effective_epoch']})")
        if effective > ceiling:
            raise Refused(f"effective epoch {effective} is above the ceiling {ceiling}")
        if tower["frozen"] is not False:
            raise Refused("the tower is frozen")

    def tower_status(self):
        result = self.rpc("abci_query", path=json.dumps("/tower/status"))
        response = result["response"]
        if int(response.get("code") or 0) != 0:
            raise Refused(f"/tower/status refused: {response.get('log')}")
        status = json.loads(base64.b64decode(response["value"], validate=True))
        if not isinstance(status, dict):
            raise Refused("/tower/status: not a JSON object")
        return status

    def tower_keys(self):
        result = self.rpc("abci_query", path=json.dumps("/tower/keys"))
        response = result["response"]
        if int(response.get("code") or 0) != 0:
            raise Refused(f"/tower/keys refused: {response.get('log')}")
        keys = json.loads(base64.b64decode(response["value"], validate=True))
        if not isinstance(keys, dict):
            raise Refused("/tower/keys: not a JSON object")
        return keys

    def check_key_schedule(self, epoch, mine):
        """Refused unless the key admission selects for `epoch` is this member's key and in
        force: the pending key from its effective epoch on, else the current key; a key
        certifies from its effective epoch up to that epoch plus max_key_age_epochs,
        exclusive (Plan 1 admit_certificate, read through /tower/keys)."""
        keys = self.tower_keys()
        pending = keys["pending"]
        if pending is not None and not isinstance(pending, dict):
            raise Refused(f"/tower/keys: pending {pending!r} is not an object or null")
        for name, value in (("current_effective_epoch", keys["current_effective_epoch"]),
                            ("max_key_age_epochs", keys["max_key_age_epochs"]),
                            ("pending effective_epoch",
                             pending["effective_epoch"] if pending else 0)):
            if not is_uint(value):
                raise Refused(f"/tower/keys: {name} {value!r} is not an integer")
        if pending is not None and epoch >= pending["effective_epoch"]:
            selected, effective = pending["key_id_hex"], pending["effective_epoch"]
        else:
            selected, effective = keys["current_key_id_hex"], keys["current_effective_epoch"]
        if not isinstance(selected, str) or selected.lower() != mine:
            raise Refused(f"the chain's committee key for epoch {epoch}, {selected}, is not "
                          f"this epoch key")
        if epoch < effective:
            raise Refused(f"epoch {epoch} is before the committee key's first epoch {effective}")
        if epoch >= effective + keys["max_key_age_epochs"]:
            raise Refused(f"the committee key expired: epoch {epoch} is past its "
                          f"{keys['max_key_age_epochs']} epochs from {effective}")

    def seat_vector_at(self, height, body=None):
        """Plan 2 Task 7 step 1: the seat vector at a tower boundary h, from the validator set
        and powers this member's own node serves at h, apportioned with the floor rule at the
        configured S, parties numbered in the node's validator order. This member is found by
        its validator address (config validator_address), not an index: the set changes.
        Refused unless S > 3N (when required), n >= 3, and this validator holds a seat.
        body: a validators_at(height) body already fetched (one snapshot for seats and votes)."""
        address = self.cfg.get("validator_address")
        if not isinstance(address, str) or not address:
            raise Refused("seats from chain state need this member's validator_address configured")
        vector = self.seats_at(height, body)
        mine = [parties for a, parties in vector.pop("allocation") if a == address.upper()]
        if not mine:
            raise Refused(f"validator {address} is not in the validator set at {height}")
        if not mine[0]:
            raise Refused(f"validator {address} holds no seat at {height} (S = {self.cfg['seats']})")
        return {**vector, "parties": mine[0]}

    def seats_at(self, height, body=None):
        """The apportionment at height (seat_vector_at without this member): {"height", "n",
        "seats": [[address, count]], "allocation": [[address, parties]]}."""
        try:
            validators = json.loads(body if body is not None else self.validators_at(height))["result"]["validators"]
            entries = [(v["address"].upper(), int(v["voting_power"])) for v in validators]
            allocation = floor_seats([p for _, p in entries], int(self.cfg["seats"]))
        except (KeyError, IndexError, TypeError, ValueError, AttributeError, RecursionError) as e:
            raise Refused(f"validators at {height}: malformed set: {type(e).__name__}: {e}") from e
        seats, n = int(self.cfg["seats"]), sum(len(a) for a in allocation)
        if self.cfg.get("require_floor_guarantee", True) and not seats > 3 * len(entries):
            raise Refused(f"validators at {height}: the floor rule's guarantee needs S > 3N: "
                          f"S = {seats}, N = {len(entries)}")
        if n < 3:
            raise Refused(f"validators at {height}: the committee has {n} seats; the MPC needs at least 3")
        return {"height": height, "n": n,
                "seats": [[a, len(parties)] for (a, _), parties in zip(entries, allocation)],
                "allocation": [[a, parties] for (a, _), parties in zip(entries, allocation)]}

    def validators_at(self, height):
        """validators?height=h, every page (asking 100 per page; the default is 30), as one
        body whose count is the whole set. Refused on an empty, short-counted, repeated,
        overflowing or inconsistent page, or a total outside 1..MAX_VALIDATORS."""
        collected, seen, total, block_height, page = [], set(), None, None, 0
        while total is None or len(collected) < total:
            page += 1
            result = self.rpc("validators", height=height, page=page, per_page=100)
            chunk = result["validators"]
            if not isinstance(chunk, list):
                raise Refused(f"validators at {height}: page {page} has no validator list")
            if total is None:
                total, block_height = int(result["total"]), result["block_height"]
                if not 1 <= total <= MAX_VALIDATORS:
                    raise Refused(f"validators at {height}: total {total} is outside "
                                  f"1..{MAX_VALIDATORS}")
            if int(result["total"]) != total or result["block_height"] != block_height \
                    or str(block_height) != str(height):
                raise Refused(f"validators at {height}: page {page} disagrees with page 1 "
                              f"(total {result['total']}, block_height {result['block_height']})")
            if not chunk:
                raise Refused(f"validators at {height}: page {page} is empty "
                              f"({len(collected)} of {total} so far)")
            if int(result["count"]) != len(chunk):
                raise Refused(f"validators at {height}: page {page} reports count "
                              f"{result['count']} but serves {len(chunk)}")
            if len(collected) + len(chunk) > total:
                raise Refused(f"validators at {height}: page {page} overflows the total "
                              f"({len(collected)} + {len(chunk)} > {total})")
            for v in chunk:
                if v["address"] in seen:
                    raise Refused(f"validators at {height}: page {page} repeats {v['address']}")
                seen.add(v["address"])
            collected += chunk
        body = {"jsonrpc": "2.0", "id": -1,
                "result": {"block_height": block_height, "validators": collected,
                           "count": str(total), "total": str(total)}}
        return json.dumps(body).encode()

    def rpc_raw(self, method, **params):
        """GET {rpc}/method?params on this member's own node: the JSON-RPC body, as served."""
        url = self.cfg["rpc"].rstrip("/") + "/" + method
        if params:
            url += "?" + urllib.parse.urlencode(params)
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        try:
            with opener.open(url, timeout=float(self.cfg.get("rpc_timeout_s", 10))) as resp:
                body = resp.read(RPC_LIMIT + 1)
        except urllib.error.HTTPError as e:
            # CometBFT's URI interface answers a JSON-RPC error with HTTP 500: the error is the
            # body (e.g. the mempool's "tx already exists in cache")
            try:
                error = json.loads(e.read(RPC_LIMIT + 1))["error"]
            except (ValueError, KeyError, TypeError, OSError, RecursionError):
                raise Refused(f"node RPC {method}: {e}") from e
            raise Refused(f"node RPC {method}: {error}") from e
        except (OSError, urllib.error.URLError, http.client.HTTPException) as e:
            raise Refused(f"node RPC {method}: {e}") from e
        if len(body) > RPC_LIMIT:
            raise Refused(f"node RPC {method}: reply exceeds {RPC_LIMIT} bytes")
        try:
            reply = json.loads(body)
        except (ValueError, RecursionError) as e:
            raise Refused(f"node RPC {method}: not JSON") from e
        if not isinstance(reply, dict) or reply.get("error") or "result" not in reply:
            raise Refused(f"node RPC {method}: "
                          f"{reply.get('error') if isinstance(reply, dict) else 'not an object'}")
        return body

    def rpc(self, method, **params):
        result = json.loads(self.rpc_raw(method, **params))["result"]
        if not isinstance(result, dict):
            raise Refused(f"node RPC {method}: result is not an object")
        return result

    def vote_root(self, state, fields, request):
        """Check the request's votes on the checkpoint's vote message (more than 2/3 of the
        power) and return their root. The member keeps the vote set it checked for the
        retention window, so it can open any validator's vote later."""
        votes = self.epoch_dir(state["epoch"]) / "votes" / f"height-{fields['height']}.json"
        votes.parent.mkdir(parents=True, exist_ok=True)
        votes.write_text(json.dumps(request["finality_proof"]))
        argv = [str(self.cli), "member-check-v2", "--validator-set", str(self.path("validator_set")),
                "--finality-proof", str(votes)]
        for field in RCS.CHECKPOINT_FIELDS:
            argv += ["--" + field.replace("_", "-"), str(fields[field])]
        check = subprocess.run(argv, capture_output=True, text=True)
        if check.returncode != 0:
            votes.unlink()
            raise Refused(f"finality check failed: {check.stderr.strip()[-300:]}")
        return json.loads(check.stdout.strip().splitlines()[-1])["vote_root"]

    # --- per-run hygiene (G3) and shares at rest (G7) ------------------------------------
    # Around every run command: unseal the epoch's key shares (re-sealing any plaintext a crash
    # left, the newer copy), and afterwards, whatever happened, overwrite and delete MP-SPDZ's
    # memory dumps and this member's input files (nothing passes -m, so no run reads them
    # back), then seal the shares again. malicious-atlas keeps no MAC-key files to scrub.

    def share_roots(self, epoch):
        return [self.work(epoch), *sorted(self.epoch_dir(epoch).glob("mp-spdz-batch-*"))]

    def share_vault(self, epoch):
        if self.vault_kms is None:
            return None
        return SV.Vault(self.vault_kms, self.cfg["chain_id"], int(epoch), self.epoch_dir(epoch))

    def scrub_run_dumps(self, epoch):
        gone = []
        for root in self.share_roots(epoch):
            for p in self.parties:
                for pattern in (f"Player-Data/Input-P{p}-*", f"Player-Data/Memory-*-P{p}",
                                f"Player-Data/Memory-*-P{p}-*"):
                    for f in root.glob(pattern):
                        if f.is_file() and not f.is_symlink():
                            SV.overwrite_and_delete(f)
                            gone.append(str(f.relative_to(self.epoch_dir(epoch))))
        return gone

    @contextlib.contextmanager
    def run_hygiene(self, epoch):
        vault = self.share_vault(epoch)
        if vault is not None and self.epoch_dir(epoch).exists():
            vault.seal(self.share_roots(epoch))
            vault.unseal()
        try:
            yield
        finally:
            if self.epoch_dir(epoch).exists():
                self.scrub_run_dumps(epoch)
                if vault is not None:
                    vault.seal(self.share_roots(epoch))

    def run(self, req):
        with self.run_hygiene(req["epoch"]):
            return self.run_phase(req)

    def run_phase(self, req):
        state = self.load(req["epoch"])
        phase = req["phase"]
        self.check_ports()
        if not isinstance(req.get("slot"), int) or req["slot"] < 0:
            raise Refused("run needs a slot (a non-negative integer); this member derives its ports")
        slot = req["slot"]
        port_base = session_ports(int(req["epoch"]), slot, self.n, self.cfg["port_min"], self.cfg["port_max"],
                                  batches=self.batches)
        if "port_base" in req and req["port_base"] != port_base:
            raise Refused(f"port_base {req['port_base']!r} is not the one this member derives ({port_base})")
        if state.get("last_slot") is not None and \
                session_ports(int(req["epoch"]), state["last_slot"], self.n, self.cfg["port_min"],
                              self.cfg["port_max"], batches=self.batches) == port_base:
            raise Refused(f"slot {slot} reuses the previous run's ports")
        prog, _ = self.name(phase)
        if prog not in state.get("compiled", {}):
            raise Refused(f"{prog} is not compiled here")
        inputs, public = {p: [] for p in self.parties}, []
        request = None
        if phase == "coin":
            if state["stage"] != "installed":
                raise Refused(f"coin needs stage installed, not {state['stage']}")
            # Prop. keybias: every coin is a key-setup run, counted before its parties launch
            setup = state.setdefault("key_setup", {"runs_used": 0, "outcome": "pending", "discarded": []})
            if setup["outcome"] == "adopted":
                raise Refused("the epoch key is already adopted")
            if setup["runs_used"] >= self.r_key:
                setup["outcome"] = "exhausted"
                self.save(state)
                raise Refused(f"key-setup run cap reached: {setup['runs_used']} runs of r_key {self.r_key}")
            if "key_index" in state:
                # Rule admit, again at each run: the chain may have moved on since enroll
                with self.ledger() as ledger:
                    entry = self.admit_key_index(ledger, state["key_index"])
                    entry["runs_used"] += 1
            setup["runs_used"] += 1
        elif phase == "keygen":
            if state["stage"] != "coined":
                raise Refused(f"keygen needs stage coined, not {state['stage']}")
            if "key_index" in state:
                with self.ledger() as ledger:  # one adopted key per index, whatever the MPC epoch
                    adopted = ledger["indices"].get(str(state["key_index"]), {}).get("adopted")
                    if adopted:
                        raise Refused(f"index {state['key_index']} already has an adopted key "
                                      f"(MPC epoch {adopted['mpc_epoch']}); n_rec = 0")
        elif phase in ("a", "b"):
            if state["stage"] != "keyed":
                raise Refused(f"phase {phase} needs the epoch key (stage {state['stage']})")
            if state.get("rotated"):
                raise Refused("the epoch has ended with its rotation")  # legacy finality only
            request = state.get("requests", {}).get(str(req.get("request_id")))
            if request is None:
                raise Refused(f"request {req.get('request_id')!r} was not checked by this member")
            if request["signed"]:
                raise Refused(f"request {req['request_id']!r} is already signed")
            pending = state.get("pending")
            if self.batches > 1:
                self.check_key_copies(req["epoch"])
            if phase == "a":
                # a pending phase a whose phase b never ran (this member was stopped during it, or
                # its phase b failed before the pop) is an aborted attempt: its masks are never
                # reused and z was never opened. Refusing here would stop this member, and with it
                # the committee, for every later epoch (whole-branch review, 2026-11-14).
                state.pop("pending", None)
                # again here, not only at check time: a higher height may have been signed since
                last = state.get("last_height")
                if request["type"] == "checkpoint" and last is not None and int(request["height"]) <= last:
                    raise Refused(f"height {request['height']} is not above {last}, already signed")
                if "tower" in request:  # again here: the rotation may have been signed since its check
                    self.refuse_after_rotation(state, request["tower"]["epoch"])
                # attempt cap per mu, shared by every request with this mu and kept across
                # re-checks; charged here and written by the save below, before any party starts,
                # so a crash during phase a cannot leave an opened c~ uncounted
                budget = state.setdefault("budget", {}).setdefault(request["mu"], {"attempts_used": 0})
                if budget["attempts_used"] + self.attempts_per_window > self.kappa_max:
                    raise Refused(f"attempt cap for this mu: {budget['attempts_used']} + "
                                  f"{self.attempts_per_window} > {self.kappa_max} (kappa_max)")
                # lifetime cap per epoch key (A_tot <= a_max), charged with the per-mu cap
                used = state.get("attempts_total", 0)
                if used + self.attempts_per_window > self.a_max:
                    raise Refused(f"lifetime attempt cap for this key: {used} + "
                                  f"{self.attempts_per_window} > {self.a_max} (a_max)")
                budget["attempts_used"] += self.attempts_per_window
                state["attempts_total"] = used + self.attempts_per_window
                mu = bytes.fromhex(request["mu"])
                bits = [(byte >> b) & 1 for byte in mu for b in range(8)]
                if state.get("test_aborts", 0) < self.cfg.get("test", {}).get("abort_phase_a", 0):
                    # test only: enter a wrong mu once, so the MPC aborts this try
                    state["test_aborts"] = state.get("test_aborts", 0) + 1
                    bits[0] ^= 1
                inputs = {p: list(bits) for p in self.parties}
            else:
                if pending is None or pending["request_id"] != str(req["request_id"]):
                    raise Refused("phase b needs the matching phase a")
                if self.batches > 1:
                    if not pending.get("batches"):
                        raise Refused("phase b needs the matching phase a's batches")
                else:
                    public = self.phase_b_public(state, pending["c_tildes"])
        else:
            raise Refused(f"phase {phase!r} is not run by members")

        timeout = min(float(req.get("timeout_s", 6 * 3600)), 6 * 3600)
        state["last_slot"] = slot
        self.save(state)
        if phase in ("a", "b") and self.batches > 1:
            return self.run_batches(req, state, phase, prog, slot, request, inputs, timeout)
        # evidence for the fleet acceptance (fleet_acceptance.py): this run's party port block
        with open(self.epoch_dir(req["epoch"]) / "ports.log", "a") as log:
            log.write(json.dumps({"slot": slot, "port_base": port_base, "n": self.n, "phase": phase}) + "\n")
        outs, codes, wall = self.launch(req["epoch"], state, prog, port_base, inputs, public, timeout)
        reply = {"parties": {str(p): {"code": c, "stdout": o, "stderr": e}
                             for p, (o, e), c in zip(self.parties, outs, codes)},
                 "wall_s": round(wall, 1)}
        if set(codes) != {0}:
            if phase in ("a", "b") and request is not None:
                state.pop("pending", None)  # an aborted attempt leaves nothing to resume
                self.save(state)
            elif phase == "keygen":
                # an aborted keygen discards the run: the next key needs a fresh coin (and counts)
                self.discard_key_setup_run(state, "keygen_failed")
                self.save(state)
            return reply
        stdouts = [o for o, _ in outs]
        if len(set(stdouts)) != 1:
            raise Refused(f"this member's own parties disagree on {prog}'s outputs")
        text = stdouts[0]
        if phase == "coin":
            bits = RCS.parse_vector(text, "coin_bits")
            state["rho"] = bytes(sum(bits[8 * i + j] << j for j in range(8)) for i in range(32)).hex()
            # Remark badseeds: refuse keygen unless d(rho) = 0, before any secret is sampled
            d = rank_defect(bytes.fromhex(state["rho"]))
            reply["rank_defect"] = d
            if d:
                self.discard_key_setup_run(state, "bad_seed", rank_defect=d)
                reply["bad_seed"] = True
            else:
                state["stage"] = "coined"
        elif phase == "keygen":
            state["t"] = RCS.parse_vector(text, "keygen_t")
            if self.batches > 1:
                self.copy_key_shares(req["epoch"])  # before any phase a: no mask in them yet
            state["stage"] = "keyed"
            state.setdefault("key_setup", {"runs_used": 0, "discarded": []})["outcome"] = "adopted"
            reply["public_key"] = self.key(state)["public_key"].hex()
            if "key_index" in state:
                state["key_setup"]["run_id"] = reply["run_id"] = self.run_id(state)
                with self.ledger() as ledger:
                    ledger["indices"][str(state["key_index"])]["adopted"] = {
                        "mpc_epoch": state["epoch"], "run_id": reply["run_id"],
                        "key_id": hashlib.sha3_256(self.key(state)["public_key"]).hexdigest()}
        elif phase == "a":
            labels = ["ctilde_byte"] if self.parallel == 1 else [f"ctilde_byte_{s}" for s in range(self.parallel)]
            c_tildes = [bytes(int(v) % 256 for v in re.findall(rf"^{label} (-?\d+)", text, re.M))
                        for label in labels]
            if any(len(c) != R.CTILDE_BYTES for c in c_tildes):
                raise Refused("phase a did not open c~")
            state["pending"] = {"request_id": str(req["request_id"]), "c_tildes": [c.hex() for c in c_tildes]}
            request["attempts"] = request.get("attempts", 0) + self.parallel  # opened, as in the batched path
        else:
            label = "accept" if self.parallel == 1 else "accept_index"
            index = int(re.search(rf"^{label} (-?\d+)", text, re.M).group(1))
            accepted = index != 0
            pending = state.pop("pending")
            if accepted:
                self.take_signature(state, request, reply, text, pending["c_tildes"], index)
            reply["accepted"] = accepted
        self.save(state)
        return reply

    def run_batches(self, req, state, phase, prog, slot, request, inputs, timeout):
        """Phase a or b of b independent S-attempt batches at once (proposed P2-R89): the same mu,
        each batch in its own directory on its own port block with its own MPC randomness.

        Phase a keeps the batches that completed (their c~); phase b runs those. The request is
        signed by the lowest batch that accepted, and only over a clean prefix: every lower batch
        this member ran completed and rejected. An aborted lower batch stops the choice (no
        signature this window): with security with abort, a batch may open on one member and
        abort on another, and a member that skipped past it could sign a different sigma. Two
        members that both sign therefore sign the same batch's sigma. A second accepting batch
        opens its own z and h (its program cannot know the other batch's outcome); that is a
        second valid signature of the same mu from an independent mask, and it is neither kept
        nor submitted. It cannot freeze the tower: Plan 1's admit_conflict counts only two
        certificates of one epoch with different block hashes (same message: TOWER_NOT_A_CONFLICT),
        and a second copy of a rotation is refused like any repeat. Rejected attempts open nothing
        beyond each batch's first_accept_index."""
        epoch = int(req["epoch"])
        if phase == "a":
            batches, public = list(range(self.batches)), {}
        else:
            chosen_c = state["pending"]["batches"]
            batches = sorted(int(j) for j in chosen_c)
            public = {j: self.phase_b_public(state, chosen_c[str(j)]) for j in batches}
        runs = [{"batch": j, "work": self.make_batch_work(epoch, j) if j else self.work(epoch),
                 "port_base": session_ports(epoch, slot, self.n, self.cfg["port_min"], self.cfg["port_max"],
                                            batch=j, batches=self.batches),
                 "inputs": inputs, "public": public.get(j, [])} for j in batches]
        with open(self.epoch_dir(epoch) / "ports.log", "a") as log:
            for r in runs:
                log.write(json.dumps({"slot": slot, "port_base": r["port_base"], "n": self.n, "phase": phase,
                                      "batch": r["batch"]}) + "\n")
        results = self.launch_batches(epoch, state, prog, runs, timeout)
        per = [{"batch": r["batch"], "wall_s": round(wall, 1), "ok": set(codes) == {0},
                "parties": {str(p): {"code": c, "stdout": o, "stderr": e}
                            for p, (o, e), c in zip(self.parties, outs, codes)}}
               for r, (outs, codes, wall) in zip(runs, results)]
        reply = {"wall_s": max(b["wall_s"] for b in per), "batches": per}

        def text_of(b):
            stdouts = {p["stdout"] for p in b["parties"].values()}
            if len(stdouts) != 1:
                raise Refused(f"this member's own parties disagree on batch {b['batch']}'s {prog} outputs")
            return stdouts.pop()

        if phase == "a":
            opened = {}
            for b in per:
                if not b["ok"]:
                    continue
                text = text_of(b)
                labels = ["ctilde_byte"] if self.parallel == 1 else [f"ctilde_byte_{s}" for s in range(self.parallel)]
                c_tildes = [bytes(int(v) % 256 for v in re.findall(rf"^{label} (-?\d+)", text, re.M))
                            for label in labels]
                if any(len(c) != R.CTILDE_BYTES for c in c_tildes):
                    raise Refused(f"batch {b['batch']}'s phase a did not open c~")
                opened[str(b["batch"])] = [c.hex() for c in c_tildes]
            reply["parties"] = next((b["parties"] for b in per if b["ok"]), per[0]["parties"])
            if opened:
                state["pending"] = {"request_id": str(req["request_id"]), "batches": opened}
                request["attempts"] = request.get("attempts", 0) + self.parallel * len(opened)
            else:
                state.pop("pending", None)  # an aborted attempt leaves nothing to resume
            self.save(state)
            return reply

        pending = state.pop("pending")
        label = "accept" if self.parallel == 1 else "accept_index"
        indices, chosen, stop = {}, None, None
        for b in per:
            j = b["batch"]
            if not b["ok"]:
                indices[str(j)] = None
                if chosen is None and stop is None:
                    stop = b
                continue
            text = text_of(b)
            found = re.search(rf"^{label} (-?\d+)", text, re.M)
            indices[str(j)] = int(found.group(1)) if found else None
            if found is None:
                raise Refused(f"batch {j}'s phase b opened no {label}")
            if chosen is None and stop is None and indices[str(j)] != 0:
                chosen = (b, text)
        request.setdefault("batch_outcomes", []).append(
            {"slot": slot, "accept_index": indices, "batch": chosen[0]["batch"] if chosen else None})
        if chosen is not None:
            b, text = chosen
            self.take_signature(state, request, reply, text, pending["batches"][str(b["batch"])],
                                indices[str(b["batch"])])
            reply["batch"] = b["batch"]
        reply["parties"] = (chosen[0] if chosen else stop or per[0])["parties"]
        reply["accepted"] = chosen is not None
        self.save(state)
        return reply

    def take_signature(self, state, request, reply, text, c_tildes_hex, index):
        """The accepted attempt's sigma, from this member's own parties' output and c~."""
        # sigma from this member's own parties' output, checked before anything is stored
        c_tildes = [bytes.fromhex(c) for c in c_tildes_hex]
        if not 1 <= index <= len(c_tildes):
            self.save(state)
            raise Refused(f"accepted index {index} names no attempt of this batch")
        c_tilde = c_tildes[0] if self.parallel == 1 else c_tildes[index - 1]
        try:
            z, h = RCS.parse_vector(text, "z"), RCS.parse_vector(text, "h")
            if len(z) != R.N * R.L or len(h) != R.N * R.K:
                raise ValueError(f"z has {len(z)} and h {len(h)} coefficients")
            sigma = R.sig_encode(c_tilde, [z[R.N * i:R.N * (i + 1)] for i in range(R.L)],
                                 [[bool(b) for b in h[R.N * i:R.N * (i + 1)]] for i in range(R.K)])
            good = R.verify(self.key(state)["public_key"], bytes.fromhex(request["message"]), sigma)
        except (RuntimeError, ValueError, IndexError, OverflowError) as e:
            # out-of-range or missing opened values: refused like a failed check, and the
            # popped pending attempt is saved so the next phase a can start
            self.save(state)
            raise Refused(f"the assembled signature does not verify under the epoch key ({e})")
        if not good:
            # the opened values passed the MPC's MAC check: a bug or a corrupt host
            self.save(state)
            raise Refused("the assembled signature does not verify under the epoch key")
        request["signature"] = sigma.hex()
        reply["signature"] = sigma.hex()
        request["signed"] = True
        if request["type"] == "checkpoint":
            state["last_height"] = int(request["height"])
        elif "rotation" in request:
            # dytallix (P2-R48): the key keeps certifying epochs before effective_epoch
            state["rotation_signed"] = True
        else:
            state["rotated"] = True

    def discard_key_setup_run(self, state, reason, **detail):
        """Back to stage installed: a fresh coin is needed. keygen, a and b are compiled with A,
        so the discarded seed's programs are dropped and must be prepared again."""
        setup = state.setdefault("key_setup", {"runs_used": 0, "outcome": "pending", "discarded": []})
        setup.setdefault("discarded", []).append(
            {"run": setup["runs_used"], "reason": reason, **detail, "rho": state.pop("rho", None)})
        state["stage"] = "installed"
        drop = {self.name(p)[0] for p in ("keygen", "a", "b")}
        state["compiled"] = {k: v for k, v in state.get("compiled", {}).items() if k not in drop}

    # The chain's refusal at or before the last certified epoch (public-hooks tower_execution.rs:218,
    # code 1 via consensus_settlement.rs TxResult::invalid): another member's copy, or a later epoch.
    LANDED_LOGS = {"TOWER_EPOCH_STALE": "stale"}
    MEMPOOL_DUPLICATE = "tx already exists in cache"     # CometBFT mempool, a JSON-RPC error
    # A second copy of an admitted rotation: admit_rotation refuses the new key as the pending
    # one (KEY_REUSED), or a pending key at all (EPOCH). Landed only if /tower/keys shows it.
    ROTATION_LANDED_LOGS = ("TOWER_ROTATION_KEY_REUSED", "TOWER_ROTATION_EPOCH")

    def rotation_pending(self, rotation):
        """Whether this node's /tower/keys has exactly this rotation pending."""
        new_id = hashlib.sha3_256(bytes.fromhex(rotation["new_public_key"])).hexdigest()
        try:
            pending = self.tower_keys().get("pending")
            return isinstance(pending, dict) and pending.get("key_id_hex").lower() == new_id \
                and pending.get("effective_epoch") == rotation["effective_epoch"]
        except (Refused, KeyError, ValueError, TypeError, AttributeError, RecursionError):
            return False  # an unreadable reply: not shown landed

    def submit(self, req):
        """Assemble the certificate from what this member derived and signed, and submit it
        through its own node (P2-SIG). Reported once, never retried here: the scheduler or the
        Task 9 daemon decides whether to try again."""
        state = self.load(req["epoch"])
        rid = str(req.get("request_id"))
        request = state.get("requests", {}).get(rid)
        if request is None:
            raise Refused(f"request {rid!r} was not checked by this member")
        if not request["signed"] or "signature" not in request:
            raise Refused(f"request {rid!r} is not signed")
        tower, rotation = request.get("tower"), request.get("rotation")
        public_key = self.key(state)["public_key"].hex()
        if tower is not None:
            what, kind = "certificate", "checkpoint_certificate"
            argv = ["dytallix-assemble-certificate", "--epoch", str(tower["epoch"]),
                    "--height", str(tower["height"]), "--block-hash", tower["block_hash"],
                    "--digest", tower["digest"], "--public-key", public_key]
        elif rotation is not None:
            # Plan 1 tower_execution.rs ROTATION_KIND, routed by consensus_settlement.rs wire()
            what, kind = "rotation", "committee_rotation"
            argv = ["dytallix-assemble-rotation", "--effective-epoch", str(rotation["effective_epoch"]),
                    "--new-key", rotation["new_public_key"], "--signer-key", public_key]
        else:
            raise Refused("only dytallix checkpoint and rotation requests are submitted by members")
        out = subprocess.run([str(self.cli), argv[0], "--chain-id", self.cfg["chain_id"], *argv[1:],
                              "--signature", request["signature"]], capture_output=True, text=True)
        try:
            built = json.loads(out.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            built = {}
        if out.returncode != 0 or built.get("valid") is not True:
            raise Refused(f"the {what} does not verify: {built.get('error') or out.stderr.strip()[-300:]}")
        tx = json.dumps({"type": kind,
                         "envelope_base64": base64.b64encode(bytes.fromhex(built["encoded_hex"])).decode()},
                        separators=(",", ":")).encode()
        try:
            result = json.loads(self.rpc_raw("broadcast_tx_sync", tx="0x" + tx.hex()))["result"]
        except Refused as e:
            if self.MEMPOOL_DUPLICATE not in str(e):
                raise
            result = {"code": None, "log": self.MEMPOOL_DUPLICATE, "already": "in the mempool"}
        code, log = result.get("code"), str(result.get("log", ""))
        # "done": nothing more for this member to send for the epoch. It does not mean the epoch
        # is on chain: code 0 only enters the mempool, and TOWER_EPOCH_STALE also answers an epoch
        # skipped because a later one was certified. Task 9 reads /tower/status for that.
        if "already" in result:
            outcome = "in_mempool"
        elif code == 0:
            outcome = "admitted"
        elif tower is not None and log in self.LANDED_LOGS:
            outcome = "stale"
        elif rotation is not None and log in self.ROTATION_LANDED_LOGS and self.rotation_pending(rotation):
            outcome = "landed"
        else:
            outcome = "rejected"
        reply = {"outcome": outcome, "done": outcome != "rejected", "code": code, "log": log,
                 "hash": result.get("hash")}
        if outcome == "stale":
            try:
                reply["last_certified_epoch"] = self.tower_status().get("last_certified_epoch")
            except Refused as e:
                reply["last_certified_epoch_error"] = str(e)
        request["submitted"] = reply
        self.save(state)
        return reply

    def scrub(self, req):
        """Overwrite and delete everything secret this member holds for the epoch: inputs,
        key shares (Persistence), TLS keys, and MP-SPDZ's memory dumps (Memory-*-P<i>).

        "when": absent or "stop" scrubs (a deliberate end). "new_key_in_force" (Task 8 step 0)
        scrubs only after this key signed a rotation and this member's own node shows the
        rotation's new key in force (/tower/keys current); otherwise Refused, nothing deleted."""
        state = self.load(req["epoch"])
        when = req.get("when", "stop")
        if when == "new_key_in_force":
            self.check_new_key_in_force(state)
        elif when != "stop":
            raise Refused(f"unknown scrub condition {when!r}")
        work = self.work(req["epoch"])
        paths = []
        # batch directories (P2-R89) hold key-share copies, inputs and memory dumps of their own
        for root in [work, *sorted(self.epoch_dir(req["epoch"]).glob("mp-spdz-batch-*"))]:
            for p in self.parties:
                for pattern in (f"Player-Data/Input-P{p}-*", f"Player-Data/P{p}.key",
                                f"Player-Data/Memory-*-P{p}", f"Player-Data/Memory-*-P{p}-*",
                                f"Persistence/Transactions-*P{p}.data"):
                    paths += [f for f in root.glob(pattern) if f.is_file() and not f.is_symlink()]
        for f in sorted(set(paths)):
            size = f.stat().st_size
            with open(f, "r+b") as handle:
                handle.write(b"\0" * size)
                handle.flush()
                os.fsync(handle.fileno())
            f.unlink()
        vault = self.share_vault(req["epoch"])
        destroyed = vault.destroy() if vault is not None else []  # H-erase: the wrapped data key
        state["stage"] = "scrubbed"
        self.save(state)
        return {"vault_destroyed": destroyed, "scrubbed": [str(f.relative_to(work) if f.is_relative_to(work) else
                                 f.relative_to(self.epoch_dir(req["epoch"]))) for f in sorted(set(paths))]}

    def status(self, req):
        """What a restarted scheduler needs (stage, last_slot, rotation_signed) and, with
        tower_epoch, whether this member's own node shows that epoch certified."""
        state = self.load(req["epoch"])
        reply = {"stage": state["stage"], "last_slot": state.get("last_slot"),
                 "rotation_signed": bool(state.get("rotation_signed"))}
        if "tower_epoch" in req:
            tower_epoch = request_uint(req, "tower_epoch")
            try:
                last = self.tower_status()["last_certified_epoch"]
            except (KeyError, IndexError, TypeError, ValueError, AttributeError, RecursionError) as e:
                raise Refused(f"malformed node reply: {type(e).__name__}: {e}") from e
            if last is not None and not is_uint(last):
                raise Refused(f"/tower/status: last_certified_epoch {last!r} is not an integer")
            reply.update(last_certified_epoch=last, certified=last is not None and last >= tower_epoch)
        return reply

    def self_check(self, req):
        """Task 8a step 1, the start-up gate: serve only while this member holds key shares
        (stage "keyed") for a key its own node's /tower/keys has as current, or as pending (an
        incoming committee). Read-only. Fails closed on an unreachable node or a malformed
        reply. Any other key is RECOVERY_KEY_MISMATCH, logged: the committee must be
        re-anchored by governance (8b), never served from a stale share."""
        epoch = req["epoch"]
        state = self.load(epoch)
        if state["stage"] != "keyed":
            raise Refused(f"no key shares to serve: stage {state['stage']!r}")
        mine = hashlib.sha3_256(self.key(state)["public_key"]).hexdigest()
        keys = self.tower_keys()
        try:
            current = keys["current_key_id_hex"].lower()  # key ids compared lowercase (P2-R62)
            pending = keys["pending"]
            if pending is not None and not isinstance(pending, dict):
                raise Refused(f"/tower/keys: pending {pending!r} is not an object or null")
            pending_id = pending["key_id_hex"].lower() if pending else None
        except (KeyError, IndexError, TypeError, ValueError, AttributeError, RecursionError) as e:
            raise Refused(f"malformed node reply: {type(e).__name__}: {e}") from e
        if mine == current:
            role = "current"
        elif mine == pending_id:
            role = "pending"
        else:
            message = (f"RECOVERY_KEY_MISMATCH: epoch {epoch} key {mine[:16]}.. is neither the "
                       f"node's current key {current[:16]}.. nor its pending key "
                       f"{(pending_id or 'none')[:16]}")
            print(message, file=sys.stderr, flush=True)
            raise Refused(message)
        return {"serve": True, "key": role, "key_id_hex": mine}

    def prune(self, req):
        """Task 9 step 2: the node bodies kept under votes/height-H (openings, accountability)
        stay until the chain's evidence window has passed: deleted once this member's own node
        is past H + /tower/status evidence_horizon_blocks. A chain without a horizon (null) keeps
        them all. Fails closed (nothing deleted) on an unreachable node or a malformed reply."""
        votes = self.epoch_dir(req["epoch"]) / "votes"
        tower = self.tower_status()
        captures = self.prune_captures(req["epoch"], tower)
        window = tower.get("evidence_horizon_blocks")
        if window is None:
            return {"pruned": [], "window": None, "captures": captures}
        if not is_uint(window):
            raise Refused(f"/tower/status: evidence_horizon_blocks {window!r} is not an integer")
        head = self.head()
        pruned = []
        for d in sorted(votes.glob("height-*") if votes.is_dir() else [],
                        key=lambda p: int(p.name[7:]) if p.name[7:].isdigit() else -1):
            if not re.fullmatch(r"height-\d+", d.name) or not d.is_dir():
                continue
            height = int(d.name[7:])
            if height + window < head:
                shutil.rmtree(d)
                pruned.append(height)
        return {"pruned": pruned, "window": window, "head": head, "captures": captures}

    def head(self):
        try:
            return int(self.rpc("status")["sync_info"]["latest_block_height"])
        except (KeyError, TypeError, ValueError) as e:
            raise Refused(f"malformed node reply: {type(e).__name__}: {e}") from e

    def prune_captures(self, epoch, tower):
        """Boundaries kept by capture go once no checkpoint can use them: their epoch is
        certified (H <= last certified epoch * E), or this member's own node is at H + E or
        past, where the daemon skips the epoch. A successful check has copied the bodies under
        votes/height-H, which the evidence window governs. Returns the heights deleted."""
        root = self.epoch_dir(epoch) / "boundaries"
        kept = sorted(int(d.name[7:]) for d in (root.iterdir() if root.is_dir() else [])
                      if re.fullmatch(r"height-\d+", d.name) and d.is_dir())
        if not kept:
            return []
        last = tower.get("last_certified_epoch")
        if last is not None and not is_uint(last):
            raise Refused(f"/tower/status: last_certified_epoch {last!r} is not an integer")
        certified = -1 if last is None else last * self.epoch_length
        head = self.head()
        pruned = [h for h in kept if h <= certified or head >= h + self.epoch_length]
        for h in pruned:
            shutil.rmtree(root / f"height-{h}")
        return pruned

    def check_new_key_in_force(self, state):
        if not state.get("rotation_signed"):
            raise Refused("this key has no signed rotation: its successor cannot be in force")
        new_id = hashlib.sha3_256(bytes.fromhex(state["rotation"]["new_public_key"])).hexdigest()
        try:
            current = self.tower_keys()["current_key_id_hex"].lower()
        except (KeyError, IndexError, TypeError, ValueError, AttributeError, RecursionError) as e:
            raise Refused(f"malformed node reply: {type(e).__name__}: {e}") from e
        if current != new_id:
            raise Refused(f"the new key {new_id[:16]}.. is not in force on this node (current {current[:16]}..)")

    # --- helpers ------------------------------------------------------------------

    def launch(self, epoch, state, prog, port_base, inputs, public, timeout=6 * 3600):
        """Start this member's parties on its own inputs; outputs go to files, not pipes."""
        return self.collect(self.start(self.work(epoch), state, prog, port_base, inputs, public), timeout)

    def launch_batches(self, epoch, state, prog, runs, timeout=6 * 3600):
        """Batches (P2-R89): every batch's parties are started before any is waited for, so the
        batches run at once; [(outs, codes, wall)] in the order of runs."""
        started = [self.start(r["work"], state, prog, r["port_base"], r["inputs"], r["public"]) for r in runs]
        return [self.collect(s, timeout) for s in started]

    def start(self, work, state, prog, port_base, inputs, public):
        (work / IP_FILE).write_text("".join(f"{a}:{port_base + p}\n" for p, a in enumerate(state["addresses"])))
        (work / "Programs" / "Public-Input" / prog).write_text(" ".join(str(v) for v in public) + "\n")
        for p, values in inputs.items():
            (work / "Player-Data" / f"Input-P{p}-0").write_text(" ".join(str(v) for v in values) + "\n")
        host = HOSTS.Host(work)
        env = host.library_env()
        args = ["-b", str(self.batch)] if self.batch else []
        procs, files = [], []
        t0 = time.time()
        for p in self.parties:
            out = open(work / "logs" / f"{prog}-P{p}.out", "w+")
            err = open(work / "logs" / f"{prog}-P{p}.err", "w+")
            cmd = [*host.time_prefix(), f"./{self.protocol}", "-N", str(self.n), "-p", str(p),
                   "-ip", IP_FILE, *args, "-OF", ".", prog]
            procs.append(subprocess.Popen(cmd, cwd=work, env=env, stdout=out, stderr=err, text=True))
            files.append((out, err))
        return procs, files, t0

    def collect(self, started, timeout):
        procs, files, t0 = started
        deadline = t0 + float(timeout)
        codes = []
        for pr in procs:
            try:
                codes.append(pr.wait(timeout=max(1.0, deadline - time.time())))
            except subprocess.TimeoutExpired:
                # a hung party (a peer that never connected or stopped answering): end all of ours
                for other in procs:
                    if other.poll() is None:
                        other.kill()
                codes = [other.wait() for other in procs]
                files[0][1].write(f"\nmember: phase timed out after {timeout} s; parties killed\n")
                break
        wall = time.time() - t0
        outs = []
        for out, err in files:
            out.seek(0)
            err.seek(0)
            outs.append((out.read(), err.read()))
            out.close()
            err.close()
        return outs, codes, wall

    def phase_b_public(self, state, c_tildes_hex):
        """Phase b's public input: t0, then per attempt c~, NTT(c) and c t0, from this member's
        own key and the c~ its own phase a opened."""
        key = self.key(state)
        public = RCS.flatten(key["t0"])
        for c_tilde in map(bytes.fromhex, c_tildes_hex):
            c_hat = R.ntt(R.sample_in_ball(c_tilde))
            ct0 = [R.poly_mul(c_hat, p) for p in key["t0"]]
            public += RCS.challenge_public(c_tilde, c_hat, ct0)
        return public

    def key(self, state):
        return R.public_key_from_t(bytes.fromhex(state["rho"]), state["t"])

    def validator_set_hash(self):
        if self.cfg.get("finality", "mldsa-votes") == "cometbft":
            return self.cfg["validator_set_hash"]
        return self.cli_text(["validator-set-hash", "--validator-set", str(self.path("validator_set"))])

    def verify_finality(self, state, kind, message, request, set_hash):
        if self.cfg.get("finality", "mldsa-votes") == "cometbft":
            base = [str(self.qc_cometbft), "verify" if kind == "checkpoint" else "verify-tx",
                    "--rpc", self.cfg["rpc"], "--chain-id", self.cfg["chain_id"],
                    "--validators-hash", set_hash]
            if kind == "checkpoint":
                cmd = base + ["--height", str(request["height"]), "--block-hash", request["block_hash"]]
            else:
                cmd = base + ["--height", str(request["authorization_height"]),
                              "--tx", "qc-rotation=" + hashlib.sha256(message).hexdigest()]
            check = subprocess.run(cmd, capture_output=True, text=True)
            if check.returncode != 0:
                raise Refused(f"finality check failed: {check.stdout.strip()[-300:]}")
            return
        proof = self.epoch_dir(state["epoch"]) / "proofs" / f"{hashlib.sha256(message).hexdigest()}.json"
        proof.parent.mkdir(parents=True, exist_ok=True)
        proof.write_text(json.dumps(request["finality_proof"]))
        check = subprocess.run([str(self.cli), "member-check", "--message", message.hex(),
                                "--validator-set", str(self.path("validator_set")),
                                "--validator-set-hash", set_hash, "--finality-proof", str(proof)],
                               capture_output=True, text=True)
        if check.returncode != 0 or bytes.fromhex(check.stdout.strip()) != message:
            raise Refused(f"finality check failed: {check.stderr.strip()[-300:]}")

    def cli_text(self, argv):
        return subprocess.run([str(self.cli), *argv], check=True, capture_output=True,
                              text=True).stdout.strip()

    def cli_hex(self, argv):
        return bytes.fromhex(self.cli_text(argv))


def is_uint(value):
    """A JSON integer >= 0 (not a bool, float or string)."""
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


def request_uint(request, field):
    value = request.get(field)
    if not is_uint(value) or value >= 1 << 63:
        raise Refused(f"the request's {field} {value!r} is not an integer in 0..2^63-1")
    return value


def party_certificate_problem(pem, party):
    """None if pem is one self-signed CA:FALSE ML-DSA-65 certificate with subject exactly
    CN=P<party> and subjectAltName exactly DNS:P<party>; else what is wrong. MP-SPDZ trusts every certificate in Player-Data and checks
    only the peer name (ssl_sockets.h add_verify_path, host_name_verification), so a certificate
    naming another party, or one that can issue, lets its holder impersonate an honest seat."""
    if pem.count("-----BEGIN") != 1 or pem.count("-----BEGIN CERTIFICATE-----") != 1:
        return "is not a single certificate"
    with tempfile.NamedTemporaryFile("w", suffix=".pem", delete=False) as f:
        f.write(pem)
    try:
        names = subprocess.run([OPENSSL, "x509", "-in", f.name, "-noout", "-subject", "-issuer",
                                "-nameopt", "RFC2253"], capture_output=True, text=True)
        text = subprocess.run([OPENSSL, "x509", "-in", f.name, "-noout", "-text"],
                              capture_output=True, text=True)
        signed = subprocess.run([OPENSSL, "verify", "-CAfile", f.name, f.name],
                                capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if names.returncode != 0 or text.returncode != 0:
        return "does not parse"
    fields = dict(line.split("=", 1) for line in names.stdout.splitlines() if "=" in line)
    want = f"CN=P{int(party)}"
    if fields.get("subject", "").strip() != want:
        return f"is not exactly {want} (subject {fields.get('subject', '').strip()!r})"
    lines = [line.strip() for line in text.stdout.splitlines()]
    if fields.get("issuer", "").strip() != want or signed.returncode != 0:
        return "is not self-signed"
    if not any(line.startswith("CA:FALSE") for line in lines) or any(line.startswith("CA:TRUE") for line in lines):
        return "is not CA:FALSE"
    # exactly one alternative name, DNS:P<party>: OpenSSL 4 checks the peer name only against
    # subjectAltName (no CN fallback), and any other name would let the holder pass as that name
    sans = [i for i, line in enumerate(lines) if "Subject Alternative Name" in line]
    if len(sans) != 1 or sans[0] + 1 >= len(lines) or lines[sans[0] + 1] != f"DNS:P{int(party)}":
        return f"does not have exactly the alternative name DNS:P{int(party)}"
    # MP-SPDZ's TLS accepts only ML-DSA-65 signatures (ssl_sockets.h), so any other key cannot
    # complete a handshake; refuse it at enrolment instead
    if "Public Key Algorithm: ML-DSA-65" not in lines:
        return "is not an ML-DSA-65 key"
    return None


def fingerprint(pem):
    return hashlib.sha256(pem.encode()).hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def program_hash(work, prog):
    """SHA-256 over the schedule and every bytecode tape of a compiled program.

    The schedule's "opts:" line lists a set of runtime options in Python's set order, which
    varies between interpreters; its words are sorted before hashing. Everything else,
    the bytecode included, is hashed as written."""
    h = hashlib.sha256()
    schedule = (work / "Programs" / "Schedules" / f"{prog}.sch").read_text().splitlines()
    schedule = [" ".join(["opts:", *sorted(line.split()[1:])]) if line.startswith("opts:") else line
                for line in schedule]
    h.update(f"{prog}.sch".encode() + b"\0" + "\n".join(schedule).encode())
    for f in sorted((work / "Programs" / "Bytecode").glob(f"{prog}-*.bc")):
        h.update(f.name.encode() + b"\0" + f.read_bytes())
    return h.hexdigest()


@contextlib.contextmanager
def locked(member):
    member.state_root.mkdir(parents=True, exist_ok=True)
    with open(member.state_root / ".lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", required=True)
    ap.add_argument("--ssh", action="store_true",
                    help="take the command from SSH_ORIGINAL_COMMAND (forced-command use)")
    ap.add_argument("command", nargs="?", choices=COMMANDS)
    args = ap.parse_args()
    command = args.command
    if args.ssh:
        words = shlex.split(os.environ.get("SSH_ORIGINAL_COMMAND", ""))
        command = words[-1] if words else None
    if command not in COMMANDS:
        print(json.dumps({"error": f"unknown command {command!r}"}))
        sys.exit(2)
    try:
        req = json.loads(sys.stdin.read() or "{}")
        member = Member(args.config)
        with locked(member):
            reply = getattr(member, command.replace("-", "_"))(req)
    except (Refused, ValueError, KeyError, RecursionError, subprocess.CalledProcessError) as e:
        detail = e.stderr[-500:] if isinstance(e, subprocess.CalledProcessError) and e.stderr else ""
        print(json.dumps({"error": f"{type(e).__name__}: {e} {detail}".strip()}))
        sys.exit(1)
    print(json.dumps(reply))


if __name__ == "__main__":
    main()
