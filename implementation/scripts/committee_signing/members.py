"""The coordinator's side of member.py: schedule jobs on members, compare what they report.

A members file (JSON) lists one entry per validator host that holds seats:

    {"serial_prepare": false,
     "members": [
      {"config": "member-0.json"},
      {"config": "/etc/committee/member.json", "ssh": "committee@10.0.0.3",
       "member_py": "/opt/lattice-aggregation/scripts/committee_signing/member.py"}
    ]}

Local entries run member.py here (that is how separated members are tested on one
machine); ssh entries run it on the member's host, where an authorized_keys forced command
(`member.py --config ... --ssh`) can confine the coordinator to member.py's commands.

The coordinator holds no secret and writes no input. It relays certificates, assigns port
ranges, and refuses to continue when members disagree: on compiled program hashes, on the
public key, or on any opened value (Committee.collect).
"""
import json
import pathlib
import shlex
import subprocess
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mldsa65_ref as R  # noqa: E402
import run_committee_signing as RCS  # noqa: E402
import session as SESSION  # noqa: E402

MEMBER_PY = HERE / "member.py"


class MemberError(RuntimeError):
    pass


class Transport:
    def __init__(self, entry, base):
        self.ssh = entry.get("ssh")
        self.config = entry["config"] if self.ssh else str((base / entry["config"]).resolve())
        self.member_py = entry.get("member_py", str(MEMBER_PY))
        self.python = entry.get("python", "python3" if self.ssh else sys.executable)

    def __repr__(self):
        return f"member({self.ssh or 'local'}:{self.config})"

    def call(self, command, request, timeout=6 * 3600):
        argv = [self.python, self.member_py, "--config", self.config, command]
        if self.ssh:
            argv = ["ssh", "-o", "BatchMode=yes", self.ssh, " ".join(shlex.quote(a) for a in argv)]
        p = subprocess.run(argv, input=json.dumps(request), capture_output=True, text=True,
                           timeout=timeout)
        try:
            reply = json.loads(p.stdout.strip().splitlines()[-1])
        except (IndexError, json.JSONDecodeError):
            raise MemberError(f"{self} {command}: no reply (exit {p.returncode}): {p.stderr[-500:]}")
        if p.returncode != 0 or "error" in reply:
            raise MemberError(f"{self} {command}: {reply.get('error', reply)}")
        return reply


class MemberCommittee(RCS.Committee):
    """A committee whose seats run on members (member.py). Same interface as Committee."""

    members_check = True

    def __init__(self, members_file, parties, epoch, port, port_max, phase_timeout=3600, seats_height=None):
        path = pathlib.Path(members_file).resolve()
        spec = json.loads(path.read_text())
        self.members = [Transport(e, path.parent) for e in spec["members"]]
        # members sharing one machine (local tests): compile one at a time, since a phase a
        # compile peaks at about 4 GB
        self.serial_prepare = bool(spec.get("serial_prepare", False))
        self.parties = parties
        self.epoch = int(epoch)
        # unused in members mode: members derive their ports from the slot (member.session_ports)
        self.port = self.first_port = port
        self.port_max = port_max
        self.debug = "0"
        self.theta_args = []
        self.theta, self.parallel = "parity", 1  # set by enroll from the members
        self.env = {}
        self.measurements = []
        self.request_id = None
        self.compiled = {}
        # a member kills its parties after this long in one phase; the call itself gets slack
        self.phase_timeout = phase_timeout
        # dytallix finality (P2-R66): the boundary height whose validator set fixes the seats
        self.seats_height = seats_height

    def call_all(self, command, request, per_member=None):
        """The command on every member at once; replies in member order."""
        replies, errors = [None] * len(self.members), []

        def one(i, member):
            try:
                req = {"epoch": self.epoch, **request, **(per_member[i] if per_member else {})}
                replies[i] = member.call(command, req, timeout=self.phase_timeout + 600)
            except (MemberError, subprocess.TimeoutExpired) as e:
                errors.append(str(e))

        threads = [threading.Thread(target=one, args=(i, m)) for i, m in enumerate(self.members)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        if errors:
            raise MemberError("; ".join(errors))
        return replies

    # --- set-up -------------------------------------------------------------------

    def enroll(self):
        replies = self.call_all("enroll", {} if self.seats_height is None else {"seats_height": self.seats_height})
        n = {r["n"] for r in replies}
        if n != {self.parties}:
            raise MemberError(f"members compute committee sizes {sorted(n)}, not --parties {self.parties}")
        versions = {r.get("certificate_version", 1) for r in replies}
        if len(versions) != 1:
            raise MemberError(f"members are configured for certificate versions {sorted(versions)}")
        self.certificate_version = versions.pop()
        protocols = {r["protocol"] for r in replies}
        if len(protocols) != 1:
            raise MemberError(f"members run different protocols: {sorted(protocols)}")
        self.protocol = protocols.pop()
        ranges = {tuple(r["ports"]) for r in replies if "ports" in r}
        if any("ports" not in r for r in replies) or len(ranges) != 1:
            raise MemberError(f"members derive ports over different ranges: {sorted(ranges)}")
        shapes = {(r.get("theta", "parity"), int(r.get("parallel", 1))) for r in replies}
        if len(shapes) != 1:
            raise MemberError(f"members run different (theta, S): {sorted(shapes)}")
        self.theta, self.parallel = shapes.pop()
        batches = {int(r.get("batches", 1)) for r in replies}
        if len(batches) != 1:
            raise MemberError(f"members run different batches per window (P2-R89): {sorted(batches)}")
        self.batches = batches.pop()
        # the coordinator names programs as the members do (member.py name())
        self.theta_args = [] if self.theta == "parity" else [self.theta]
        if self.parallel > 1:
            self.theta_args = [self.theta, str(self.parallel)]
        try:
            manifest = SESSION.manifest(self.parties, replies)
        except ValueError as e:
            raise MemberError(f"{e}: a seat holder is missing from the members file") from e
        installed = self.call_all("install-manifest", {"manifest": manifest})
        if len({r["manifest_sha256"] for r in installed}) != 1:
            raise MemberError("members installed different manifests")
        self.pinned = all(r["peers_pinned"] for r in installed)
        print(f"epoch {self.epoch}: {len(self.members)} members, {self.parties} seats, "
              f"peer certificates {'pinned' if self.pinned else 'NOT pinned (relayed)'}", flush=True)

    def compile(self, a_hat, jobs):
        """Members compile from their own checkouts; their program hashes must agree."""
        request = {"epoch": self.epoch, "phases": [phase for phase, _ in jobs]}
        results = [None] * len(self.members)

        def ask(i, member, req):
            try:
                results[i] = (member.call("prepare", req, timeout=self.phase_timeout + 600), None)
            except (MemberError, subprocess.TimeoutExpired) as e:
                results[i] = (None, e)

        if self.serial_prepare:
            for i, m in enumerate(self.members):
                ask(i, m, request)
        else:
            threads = [threading.Thread(target=ask, args=(i, m, request)) for i, m in enumerate(self.members)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
        # P2-R75: members running precompiled programs refuse until they hold the compiling
        # members' roster-key attestations; the relay only carries them (members verify)
        attestations = [r["attestations"] for r, _ in results if r and "attestations" in r]
        replies = []
        for m, (reply, error) in zip(self.members, results):
            if error is not None and "no attestations (P2-R75)" in str(error) and attestations:
                reply = m.call("prepare", {**request, "attestations": attestations},
                               timeout=self.phase_timeout + 600)
            elif error is not None:
                raise MemberError(str(error))
            replies.append(reply)
        for prog in replies[0]["programs"]:
            hashes = {r["programs"].get(prog) for r in replies}
            if len(hashes) != 1:
                raise MemberError(f"members compiled different {prog}: refusing to run it")
        self.compiled.update(replies[0]["programs"])

    def dealerless_keygen(self):
        self.enroll()
        self.compile(None, [("coin", "random")])
        discarded = 0
        while True:
            self.run("coin", "random", {}, [])
            # Remark badseeds: each member computes d(rho) from the opened rho and refuses keygen
            # unless d = 0. Honest members agree (d is public); each re-coin counts towards every
            # member's own r_key cap, which ends this loop with a refusal if it is reached.
            bad = {bool(r.get("bad_seed")) for r in self.last_replies}
            if len(bad) != 1:
                raise MemberError("members disagree on the seed's rank defect")
            if not bad.pop():
                break
            discarded += 1
            print(f"coin: rank defect {self.last_replies[0].get('rank_defect')}, seed discarded; "
                  f"coin again ({discarded} discarded)", flush=True)
        self.compile(None, [("keygen", "random"), ("a", "random"), ("b", "random")])
        self.run("keygen", "random", {}, [])
        keys = {r["public_key"] for r in self.last_replies}
        if len(keys) != 1:
            raise MemberError("members derived different public keys")
        rho = bytes.fromhex(self.last_replies[0]["public_key"][:64])
        key = R.public_key_from_t(rho, RCS.parse_vector(self.last_outputs[0], "keygen_t"))
        if key["public_key"].hex() not in keys:
            raise MemberError("the opened t does not give the members' public key")
        print(f"keygen: public key {len(key['public_key'])} bytes, agreed by every member", flush=True)
        return key, {"key_setup": "dealerless", "members": len(self.members),
                     "rho": rho.hex(), "peer_certificates_pinned": self.pinned,
                     "programs": self.compiled}

    # --- requests and phases ------------------------------------------------------------

    def submit(self, name):
        """dytallix finality: every member assembles the certificate and submits it through its
        own node (member.py submit). One outcome per member, in member order; a member that
        errors gets an error outcome and does not erase the others' (unlike call_all)."""
        outcomes = [None] * len(self.members)

        def one(i, member):
            try:
                outcomes[i] = member.call("submit", {"epoch": self.epoch, "request_id": name},
                                          timeout=self.phase_timeout + 600)
            except (MemberError, subprocess.TimeoutExpired) as e:
                outcomes[i] = {"outcome": "error", "done": False, "error": str(e)[:300]}

        threads = [threading.Thread(target=one, args=(i, m)) for i, m in enumerate(self.members)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        return outcomes

    def check_request(self, name, request, message):
        """Every member checks finality and derives the message itself. Raises ValueError
        naming the members that refuse; returns one message per party (for the report)."""
        self.request_id = name
        try:
            replies = self.call_all("check", {"request_id": name, "request": request})
        except MemberError as e:
            raise ValueError(f"member refuses: {e}")
        derived = [bytes.fromhex(r["message"]) for r in replies]
        if message is None:
            # dytallix finality: the scheduler has no chain data; it compares the members'
            # own messages with each other only (a difference makes the MPC abort)
            message = derived[0]
        if any(m != message for m in derived):
            differ = [str(m) for m, r in zip(self.members, replies) if bytes.fromhex(r["message"]) != message]
            roots = sorted({r.get("vote_root") for r in replies if r.get("vote_root")})
            print(f"request {name}: members derived different messages ({', '.join(differ)}"
                  f"{'; vote roots ' + ', '.join(x[:16] for x in roots) if len(roots) > 1 else ''}); "
                  f"the MPC will abort", flush=True)
        return [message] * self.parties

    def run(self, phase, mode, party_inputs, public_values):
        """Run a phase on every member. party_inputs and public_values are ignored: each
        member writes its own parties' inputs from what it checked and saw opened."""
        prog = self.name(phase, mode)
        if phase in ("a", "b") and getattr(self, "batches", 1) > 1:
            # batches are run by members' own daemons (tower_certifier.MemberAttempt); this
            # scheduler reads one batch's party outputs
            raise MemberError("members run batches > 1: sign with their daemons, not this scheduler")
        # members derive their ports from the slot (member.session_ports); the scheduler only counts
        request = {"phase": phase, "slot": self.next_slot(), "timeout_s": self.phase_timeout}
        if phase in ("a", "b"):
            request["request_id"] = self.request_id
        t0 = time.time()
        replies = self.call_all("run", request)
        wall = time.time() - t0
        self.last_replies = replies
        by_party = {int(p): v for r in replies for p, v in r["parties"].items()}
        outs = [(by_party[p]["stdout"], by_party[p]["stderr"]) for p in range(self.parties)]
        codes = [by_party[p]["code"] for p in range(self.parties)]
        return self.collect(prog, phase, mode, outs, codes, wall)

    def scrub(self):
        try:
            self.call_all("scrub", {"when": "stop"})
        except MemberError as e:
            print(f"scrub: {e}", flush=True)

    def next_slot(self):
        """The next run's slot. The first one continues after every member's last_slot, so a
        restarted scheduler never reuses the ports of the members' previous run."""
        if not hasattr(self, "slot"):
            last = [r.get("last_slot") for r in self.call_all("status", {})]
            self.slot = max((s for s in last if s is not None), default=-1)
        self.slot += 1
        return self.slot

    def rotation_signed(self):
        """Whether any member's state holds a signed rotation (a restarted scheduler's view)."""
        return any(r.get("rotation_signed") for r in self.call_all("status", {}))

    def certified(self, tower_epoch, wait_s=60):
        """True once every member's own node shows tower_epoch certified (/tower/status
        last_certified_epoch >= tower_epoch), asked every 2 s for up to wait_s seconds."""
        deadline = time.time() + wait_s
        while True:
            try:
                if all(r.get("certified") is True
                       for r in self.call_all("status", {"tower_epoch": tower_epoch})):
                    return True
            except MemberError as e:
                print(f"certified check for tower epoch {tower_epoch}: {e}", flush=True)
            if time.time() >= deadline:
                return False
            time.sleep(2)

    def quorum_check(self, key_id_hex):
        """Task 8a step 2: before the first signing, every seat holder's self-check must serve
        key_id_hex (current or pending on its own node). A missing, refusing or disagreeing
        member means no attempt: {"ok": False, "error"}; never raises on a member's fault."""
        expected = (key_id_hex or "").lower()
        if not expected:
            return {"ok": False, "error": "no expected key id"}
        try:
            replies = self.call_all("self-check", {})
        except MemberError as e:
            return {"ok": False, "error": str(e)}
        for member, reply in zip(self.members, replies):
            try:
                serve, mine = reply["serve"], reply["key_id_hex"].lower()
            except (KeyError, TypeError, AttributeError) as e:
                return {"ok": False, "error": f"{member}: malformed self-check reply: {type(e).__name__}"}
            if serve is not True:
                return {"ok": False, "error": f"{member}: does not serve"}
            if mine != expected:
                return {"ok": False, "error": f"{member}: key {mine[:16]}.. is not {expected[:16]}.."}
        return {"ok": True, "members": len(replies)}

    def scrub_if_new_key_in_force(self):
        """Task 8 step 0: each member scrubs only once its own node shows the rotation's new
        key in force. True when every member has scrubbed; members that refused are asked
        again on the next call (a scrub repeated on scrubbed state deletes nothing more)."""
        try:
            self.call_all("scrub", {"when": "new_key_in_force"})
            return True
        except MemberError as e:
            print(f"scrub when the new key is in force: not yet ({e})", flush=True)
            return False
