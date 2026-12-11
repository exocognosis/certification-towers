"""Plan 2 Task 9: tower-certifier, the per-validator certification daemon (private).

For each tower epoch e, with h = e * E, it waits until its own node is at h + 2 (block h is
final for a certificate only then), and hands the boundary to the handover driver (Task 7),
which certifies e with this committee or hands over first. Each checkpoint is an
EpochCheckpoint: signing attempts (check, sign at S = 4, assemble, verify, submit; Task 5) are
retried until the node reaches h + E; then the epoch is skipped, recorded, and the next one
proceeds. After every boundary it appends a metrics row with the lag metric,
height - certified_height.

Steps 1-2: the schedule, and retention (the member's prune once per boundary: kept votes go
once the node is past H + the chain's evidence window). Step 3: restart behind the self-check
gate, without keygen or scrub. The wiring of `attempt` to the members' MPC follows in step 4.

`node` reads this validator's own node: height(), tower_status() (certified_height).
`attempt(epoch, committee)` runs one signing attempt and returns True once it landed.

Relay-free handover (design; disclosure addendum limitation 1). Checkpoints need no exchange
beyond the MPC itself: each member self-triggers on the chain boundary, derives its request,
window and slot from the chain, and joins the others on a phase timeout (P2-R70). A handover
does the same wherever it can, and needs exchange in three places that the MPC cannot carry:
the incoming members' enroll replies (fresh TLS certificates, roster-signed, P2-R55), the
compiling members' program attestations (roster-signed, P2-R75) and the incoming validators'
authorisations of the new key (roster-signed, P2-R67). These go through a board (P2-R81): a
passive, untrusted mailbox. Deployments use PeerBoard (P2-R87): no host, each daemon serves its
own items read-only over HTTP (--board-serve) and reads its peers' (--board-peers); FileBoard (a
shared directory) is for single-host tests and development. It triggers nothing,
chooses nothing and is never trusted: every item is signed by a roster key and verified by the
reader, the manifest and every request are built by each member itself, so a board can only
withhold or delay (the driver pauses, the lag grows, the next boundary resumes). Per validator,
at a seat change at h = e E (P2-R68, effective_epoch e), the daemon's driver calls:

  keygen   incoming member (IncomingSetup): enroll at seats_height h (P2-R66), post its enroll
           reply, pull the others', build the manifest (session.manifest, the relay's bytes),
           install, compile (posting or taking attestations), then post a roster-signed ready
           item per phase round (member ready: its node's height, manifest and program hashes)
           and run coin, then keygen, at the first window h + 2 + w B starting after the latest
           ready height of every seat holder (P2-R85; hashes must be equal), on setup slots
           2 (w mod 8) (coin) and 2 (w mod 8) + 1 (keygen), below SLOT_BASE, in incoming MPC
           epoch m + 1 (its own port half). A failed run starts a fresh ready round. No start
           slack applies: the window is fixed by the board, so a late member still meets it.
           Departing member (outgoing only): the key a board quorum authorises.
  authorise  incoming member: its own roster-key authorisation (member authorise), posted;
           outgoing member: pulls authorisations, drops any that fail verification, and
           returns those for a key its own check_incoming_quorum accepts.
  rotate   outgoing member: request "rotation-e" built by itself, signed by MemberAttempt at
           epoch e's windows and slots slot_for(e, k, phase): the old key never uses epoch e's
           slots for a checkpoint (stale seats refuse tower-e), then submitted by its own node.
           A joiner signs nothing; the driver waits for the chain to show the key.
  resubmit the rotation the member signed, or one more signing attempt of the one it checked.

Every operation gives up after deadline_blocks (2 E by default) and the driver pauses. After
the handover the daemon routes checkpoints to the member in the committee the driver names;
a committee this validator is not in is only watched (departing members). A restarted daemon
recovers the handover from member state (incoming keyed: no second keygen; outgoing rotation
checked: resubmit; new key on chain: serve the new committee). A joiner started after the
change hands over at the chain's change boundary (P2-R86: the first epoch after the last
certified one whose seats seat it; boundaries its node pruned are passed over). Each boundary after a signed
rotation, the outgoing member is asked to scrub its old shares; it does so only once its own
node shows the new key in force (P2-R63).
"""
import argparse
import contextlib
import hashlib
import json
import pathlib
import re
import sys
import threading
import time

import handover_driver as HD
import member as MEMBER
import session as SESSION

# Session slots (member.session_ports) every member derives alike, with no scheduler (P2-R70):
# slots below SLOT_BASE are setup's (coin, keygen through the relay); then two per attempt.
SLOT_BASE = 16


def slot_for(tower_epoch, attempt, phase, max_attempts):
    return SLOT_BASE + (tower_epoch * max_attempts + attempt) * 2 + (1 if phase == "b" else 0)


class NotServing(RuntimeError):
    """The start-up self-check refused (Task 8a): this member must not serve."""


class EpochCheckpoint:
    """The driver's checkpoint operation under the daemon: attempts within the epoch's window."""

    def __init__(self, node, attempt, epoch_length, retry_s=60, poll_s=5, sleep=time.sleep):
        self.node, self.attempt, self.length = node, attempt, int(epoch_length)
        self.retry_s, self.poll_s, self.sleep = retry_s, poll_s, sleep

    def checkpoint(self, epoch, committee, deadline=None):
        """True once it landed; "skipped" once the node reaches h + E without it. `deadline`
        (seconds) is unused: the window is in blocks."""
        h = epoch * self.length
        while self.height() < h + 2:
            self.sleep(self.poll_s)
        while self.height() < h + self.length:
            if self.attempt(epoch, committee):
                return True
            if self.height() < h + self.length:
                self.sleep(self.retry_s)
        return "skipped"

    def height(self):
        while True:  # an RPC blip waits, it does not cost the epoch
            try:
                return self.node.height()
            except Exception:  # noqa: BLE001
                self.sleep(self.poll_s)


class TowerCertifier:
    def __init__(self, node, driver, epoch_length, metrics, poll_s=5, sleep=time.sleep, prune=None):
        self.node, self.driver, self.length = node, driver, int(epoch_length)
        self.metrics, self.poll_s, self.sleep = metrics, poll_s, sleep
        self.prune = prune  # retention (step 2): the member's prune, once per boundary

    def start(self, self_check, keyed, bootstrap, last_epoch=None):
        """Task 9 step 3. A member with persisted shares (keyed) runs the Task 8a self-check
        before anything else and resumes after the chain's last certified epoch, without keygen;
        a fresh committee keys first (bootstrap), then checks. A refused self-check raises
        NotServing and nothing runs. The daemon never scrubs: shares outlive any exit, and only
        the member's deliberate scrub (stop, or the next key in force) removes them."""
        if not keyed():
            bootstrap()
        self_check()  # raises NotServing (RECOVERY_KEY_MISMATCH, unreachable node, no shares)
        last = self.read(lambda: self.node.tower_status().get("last_certified_epoch"))
        first = 1 if last is None else int(last) + 1
        # a late start begins at the current epoch: the ones before it are past their window
        # (nodes prune their data below the evidence window), recorded as skipped
        current = self.read(self.node.height) // self.length
        if current > first:
            self.driver.skipped.extend(range(first, current))
            first = current
        self.run(first_epoch=first, last_epoch=last_epoch)

    def start_member(self, last_epoch=None):
        """start() for a built daemon: the member's self-check gates it; keys come from the relay
        (setup) or a handover. A joiner (no current member) holds no shares until its handover's
        keygen: it has nothing to self-check before, and its incoming member is checked after."""
        serving = getattr(self, "serving", None)  # after a handover: the incoming member
        member, epoch = serving() if serving is not None else (self.member, self.mpc_epoch)
        if self.member is None and (member is None or member.load(epoch)["stage"] != "keyed"):
            first = self.joiner_change() if member is not None else None
            if first is not None:  # a late joiner: hand over at the chain's change, not where it started
                return self.run(first_epoch=first, last_epoch=last_epoch)
            return self.start(self_check=lambda: None, keyed=lambda: True, bootstrap=None, last_epoch=last_epoch)

        def self_check():
            try:
                member.self_check({"epoch": epoch})
            except MEMBER.Refused as e:
                raise NotServing(str(e)) from e

        def no_keygen():
            raise NotServing("this member holds no key shares: keygen goes through the setup relay")

        self.start(self_check=self_check, keyed=lambda: member.load(epoch)["stage"] == "keyed",
                   bootstrap=no_keygen, last_epoch=last_epoch)

    def joiner_change(self):
        """Gap 3: the epoch whose boundary a joiner hands over at, read from the chain as the
        other daemons do: the first epoch after the chain's last certified one whose seats at
        its boundary seat this validator (the old committee certifies nothing from the change
        on, P2-R66). A boundary its node has pruned is passed over. None if none is found."""
        address = str(self.incoming.cfg.get("validator_address", "")).upper()
        last = self.read(lambda: self.node.tower_status().get("last_certified_epoch"))
        current = self.read(self.node.height) // self.length
        for k in range(1 if last is None else int(last) + 1, current + 1):
            try:
                if dict(self.node.seats_at(k * self.length)).get(address):
                    return k
            except Exception:  # noqa: BLE001 - pruned or unreadable at that boundary: the next one
                continue
        return None

    def read(self, fn):
        """A node read, retried every poll_s until it answers: an RPC blip or a node restart
        makes the daemon wait, never exit (whole-branch review, 2026-11-14)."""
        while True:
            try:
                return fn()
            except Exception:  # noqa: BLE001 - the node is down or answered badly: wait
                self.sleep(self.poll_s)

    def lag_blocks(self):
        return self.node.height() - int(self.node.tower_status()["certified_height"])

    def run(self, first_epoch, last_epoch=None):
        epoch = first_epoch
        while last_epoch is None or epoch <= last_epoch:
            h = epoch * self.length
            while self.read(self.node.height) < h + 2:
                self.sleep(self.poll_s)
            try:
                report = self.driver.on_boundary(epoch)
            except Exception as e:  # a node refusal or an unreachable node: pause, next boundary retries
                report = {"epoch": epoch, "action": "error", "reason": f"{type(e).__name__}: {e}"}
            height, certified = self.read(lambda: (self.node.height(),
                                                   int(self.node.tower_status()["certified_height"])))
            row = {**report, "height": height, "certified_height": certified,
                   "lag_blocks": height - certified, "skipped": list(self.driver.skipped)}
            if self.prune is not None:
                try:
                    row["pruned"] = self.prune()["pruned"]
                except Exception as e:  # noqa: BLE001 - recorded; retention is retried next boundary
                    row["prune_error"] = f"{type(e).__name__}: {e}"
            retire = getattr(self, "retire", None)
            if retire is not None:
                try:
                    retired = retire()
                    if retired is not None:
                        row["retired"] = retired
                except Exception as e:  # noqa: BLE001 - recorded; asked again next boundary
                    row["retire_error"] = f"{type(e).__name__}: {e}"
            with open(self.metrics, "a") as fh:
                fh.write(json.dumps(row) + "\n")
            epoch += 1


class BoundaryWatch:
    """Closes the scheduling gap: the run loop reaches boundary e only after epoch e - 1's
    checkpoint returns, and an attempt (an MPC phase, up to phase_timeout_s) can overrun h = e E
    by more than a pruning node's horizon, so the check of e found h..h+2 gone (14 boundaries
    skipped on a 45-block horizon; devnets ran with --archive). This watch runs on its own
    thread, independent of attempts: each poll_s it reads the head and, once the current
    boundary h is final (head >= h + 2) and its epoch neither certified nor past its window
    (head < h + E, where the checkpoint skips it), has every member this daemon signs with keep
    h's data (MemberAttempt.capture: written to the member's own disk, never its state file).
    Every role's member keeps it: after a handover the incoming member checks the epochs the
    driver gives its committee. A refused or failed capture is tried again next poll."""

    def __init__(self, node, attempts, epoch_length, poll_s=5):
        self.node, self.attempts, self.length, self.poll_s = node, list(attempts), int(epoch_length), poll_s
        self.stopped, self.thread, self.errors = threading.Event(), None, {}

    def poll_once(self):
        """One look at the chain; returns the epochs a member kept in it."""
        head = self.node.height()
        epoch = head // self.length
        h = epoch * self.length
        last = self.node.tower_status().get("last_certified_epoch")
        if epoch < 1 or head < h + 2 or (last is not None and epoch <= int(last)):
            return []
        kept = []
        for attempt in self.attempts:
            try:
                if attempt.capture(epoch):
                    kept.append(epoch)
                self.errors.pop(id(attempt), None)
            except Exception as e:  # noqa: BLE001 - a node blip or a refusal: next poll tries again
                self.errors[id(attempt)] = f"epoch {epoch}: {type(e).__name__}: {e}"
        return kept

    def loop(self):
        while not self.stopped.is_set():
            try:
                self.poll_once()
            except Exception:  # noqa: BLE001 - the node is down or answered badly: next poll
                pass
            self.stopped.wait(self.poll_s)

    def start(self):
        self.thread = threading.Thread(target=self.loop, name="boundary-watch", daemon=True)
        self.thread.start()
        return self

    def stop(self):
        self.stopped.set()
        if self.thread is not None:
            self.thread.join(timeout=30)


class MemberAttempt:
    """Task 9 step 4 (P2-R70): one signing attempt by this validator's member, with no
    scheduler. Per tower epoch e it checks the self-derived request "tower-e" once (the member
    derives everything from its own node). Attempt k may start only while the node is in the
    first attempt_start_slack blocks of its window [h + 2 + k B, h + 2 + (k + 1) B), with
    B = attempt_blocks, and runs phase a and phase b on slot_for(e, k, phase): every member
    derives k from the chain, so a member that was refused, late or restarted rejoins the others
    at the next window instead of drifting an attempt apart (whole-branch review, 2026-11-14).
    max_attempts, attempt_blocks, attempt_start_slack and phase_timeout_s are pinned in the
    member's config, so that members agree on slots; B must exceed one attempt's duration.
    Opt-in window_deadline (with block_seconds, the chain's block time): each phase may run only
    until attempt k's window ends, instead of the fixed phase_timeout_s, so a member stuck waiting
    for an absent peer is free when window k + 1 starts. With a wider attempt_start_slack, a late
    member then joins the window it is in, and the others' MPC waits for it inside that window.
    Once phase b is accepted the member submits through its own node; a signed request whose
    submission is not done is submitted again. True once done."""

    def __init__(self, member, mpc_epoch, epoch_length, height, log=None, clock=time.time):
        cfg = member.cfg
        self.member, self.mpc_epoch, self.length, self.height = member, mpc_epoch, int(epoch_length), height
        self.max_attempts = int(cfg.get("max_attempts", 64))
        self.attempt_blocks = int(cfg.get("attempt_blocks", 150))
        self.start_slack = int(cfg.get("attempt_start_slack", 2))
        self.phase_timeout_s = int(cfg.get("phase_timeout_s", 3600))
        self.window_deadline = bool(cfg.get("window_deadline", False))
        self.block_seconds = float(cfg.get("block_seconds") or 0)
        if self.window_deadline and self.block_seconds <= 0:
            raise ValueError("window_deadline needs block_seconds > 0 in the member's config")
        self.checked, self.used = set(), {}  # tower epochs checked; tower epoch -> attempts started
        self.log, self.clock, self.missed, self.refusal = log, clock, set(), {}

    def note(self, **row):
        """P2-R96, observe only: one JSON line per decision (check, missed window, phase), so a
        run shows when a member saw a window, how far into it, and why a party exited."""
        if self.log is None:
            return
        try:
            with open(self.log, "a") as fh:
                fh.write(json.dumps({"t": round(self.clock(), 1), "mpc_epoch": self.mpc_epoch, **row},
                                    sort_keys=True) + "\n")
        except OSError:
            pass

    def __call__(self, tower_epoch, committee):
        return self.sign(tower_epoch, f"tower-{tower_epoch}", {
            "type": "checkpoint", "epoch": tower_epoch, "height": tower_epoch * self.length, "self_derived": True})

    def sign(self, tower_epoch, rid, request):
        """One attempt at request rid in tower epoch tower_epoch's windows and slots: a
        checkpoint, or a handover's rotation (rid rotation-e, request built by the daemon).
        request None: only a request the member checked already is signed or resubmitted."""
        if rid not in self.checked and rid in self.member.load(self.mpc_epoch).get("requests", {}):
            self.checked.add(rid)  # checked before a restart: the node may have pruned h since
        if rid not in self.checked:
            if request is None:
                return False
            t0 = self.clock()
            try:
                self.member.check({"epoch": self.mpc_epoch, "request_id": rid, "request": request})
            except MEMBER.Refused as e:
                if self.refusal.get(rid) != str(e):  # once per distinct reason, not every poll
                    self.refusal[rid] = str(e)
                    self.note(event="check_refused", rid=rid, s=round(self.clock() - t0, 2),
                              error=str(e)[-300:])
                return False  # e.g. the node is not at h + 2 yet: the next call checks again
            self.checked.add(rid)
            self.note(event="checked", rid=rid, s=round(self.clock() - t0, 2))
        state = self.member.load(self.mpc_epoch).get("requests", {}).get(rid, {})
        if state.get("signed"):  # signed earlier: (re)submit, never sign again
            return bool(self.member.submit({"epoch": self.mpc_epoch, "request_id": rid}).get("done"))
        height = self.height()
        k, into = divmod(height - (tower_epoch * self.length + 2), self.attempt_blocks)
        if k < 0 or into >= self.start_slack or k in self.used.setdefault(rid, set()) \
                or k >= self.max_attempts:
            if 0 <= k < self.max_attempts and into >= self.start_slack and k not in self.used.get(rid, ()) \
                    and (rid, k) not in self.missed:
                self.missed.add((rid, k))
                self.note(event="missed_window", rid=rid, k=k, into=into, height=height)
            return False  # not at the start of an unused window: wait for the next one
        self.used[rid].add(k)
        window_end = tower_epoch * self.length + 2 + (k + 1) * self.attempt_blocks
        for phase in ("a", "b"):
            t0 = self.clock()
            timeout_s = self.phase_timeout_s
            if self.window_deadline:
                left = window_end - self.height()
                if left <= 0:  # window k is over: start nothing in it (an unrun phase b aborts the attempt)
                    self.note(event="window_ended", rid=rid, k=k, phase=phase)
                    return False
                timeout_s = max(1, min(self.phase_timeout_s, int(left * self.block_seconds)))
            try:
                reply = self.member.run({"epoch": self.mpc_epoch, "phase": phase, "request_id": rid,
                                         "slot": slot_for(tower_epoch, k, phase, self.max_attempts),
                                         "timeout_s": timeout_s})
            except MEMBER.Refused as e:
                self.note(event="run_refused", rid=rid, k=k, into=into, phase=phase, error=str(e)[-300:])
                return False
            parties = reply.get("parties", {})
            self.note(event="phase", rid=rid, k=k, into=into, height=height, phase=phase,
                      s=round(self.clock() - t0, 1), wall_s=reply.get("wall_s"),
                      codes={p: v.get("code") for p, v in parties.items()},
                      stderr={p: str(v.get("stderr") or "")[-200:] for p, v in parties.items()
                              if v.get("code") != 0},
                      accepted=reply.get("accepted"))
            if any(p["code"] != 0 for p in reply["parties"].values()):
                return False  # a party failed (a member absent or late past the timeout)
        if not reply.get("accepted"):
            return False
        return bool(self.member.submit({"epoch": self.mpc_epoch, "request_id": rid}).get("done"))

    def capture(self, tower_epoch):
        """Keep tower epoch e's boundary data (validators at h, blocks h..h+2) in the member,
        for its check of "tower-e" whenever the attempt loop gets there (BoundaryWatch). True
        once read and kept; False if kept already."""
        return bool(self.member.capture({"epoch": self.mpc_epoch,
                                         "height": tower_epoch * self.length})["captured"])


NAME = re.compile(r"[A-Za-z0-9._-]+")
SETUP_WINDOWS = SLOT_BASE // 2  # setup slots 0..SLOT_BASE-1: coin 2 (w mod 8), keygen 2 (w mod 8) + 1


def handover_topic(chain_id, effective):
    return f"{chain_id}/handover-{int(effective)}"


class FileBoard:
    """The handover board (P2-R81): a passive, untrusted mailbox, here a directory
    (shared, synced or served; any store with put/get will do). Items are JSON objects under a
    topic; every item a reader uses is roster-signed and verified by it, so the board can only
    withhold or delay. An unreadable item is skipped."""

    def __init__(self, root):
        self.root = pathlib.Path(root)

    def path(self, topic, name=None):
        parts = topic.split("/") + ([name] if name is not None else [])
        if not all(NAME.fullmatch(p) and p not in (".", "..") for p in parts):
            raise ValueError(f"board path {parts} is not plain names")
        return self.root.joinpath(*parts)

    def put(self, topic, name, obj):
        path = self.path(topic, name + ".json")
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_name(f".{path.name}.tmp")
        tmp.write_text(json.dumps(obj, sort_keys=True))
        tmp.replace(path)

    def get(self, topic):
        out, d = {}, self.path(topic)
        for f in sorted(d.glob("*.json")) if d.is_dir() else []:
            try:
                obj = json.loads(f.read_text())
            except (OSError, ValueError):
                continue
            if isinstance(obj, dict):
                out[f.name[:-len(".json")]] = obj
        return out


class PeerBoard(FileBoard):
    """The board with no host (gap 2): this daemon's own items stay in its own directory and
    are served read-only over HTTP (GET /<topic> -> {name: item}); get() merges its own items
    with what each peer serves. A peer can withhold or garble only what it serves; its replies
    are size-bounded, non-objects are dropped, and a peer never replaces this member's own item.
    Readers verify every item they use, as with any board (P2-R81)."""

    MAX_REPLY = 4 << 20

    def __init__(self, root, peers=(), timeout_s=10):
        super().__init__(root)
        self.peers, self.timeout_s, self.server, self.url = list(peers), timeout_s, None, None

    def serve(self, host, port):
        import http.server
        import threading
        import urllib.parse
        board = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                try:
                    body = json.dumps(FileBoard.get(board, urllib.parse.unquote(self.path).strip("/"))).encode()
                except ValueError:
                    self.send_error(404)
                    return
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        self.server = http.server.ThreadingHTTPServer((host, port), Handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.url = f"http://{host}:{self.server.server_address[1]}"
        return self.url

    def close(self):
        if self.server is not None:
            self.server.shutdown()
            self.server.server_close()

    def get(self, topic):
        import urllib.request
        own = super().get(topic)
        out = {}
        for peer in self.peers:
            try:
                with urllib.request.urlopen(f"{peer.rstrip('/')}/{topic}", timeout=self.timeout_s) as reply:
                    data = reply.read(self.MAX_REPLY + 1)
                if len(data) > self.MAX_REPLY:
                    continue  # too big: withheld
                items = json.loads(data)
            except Exception:  # noqa: BLE001 - unreachable, refused or not JSON: withheld
                continue
            if isinstance(items, dict):
                for name, item in items.items():
                    if isinstance(name, str) and NAME.fullmatch(name) and isinstance(item, dict):
                        out.setdefault(name, item)
        return {**out, **own}  # this member's own items win


def failed(reply):
    return any(p["code"] != 0 for p in reply["parties"].values())


class IncomingSetup:
    """keygen of the incoming committee by one of its members, without the relay (see the design
    above): enroll, post, manifest, compile, coin and keygen at chain windows on setup slots.
    key(seats_height) returns the new public key, or raises HandoverError after deadline_blocks."""

    def __init__(self, member, mpc_epoch, board, height, sleep=time.sleep, poll_s=5, prepare_lock=None,
                 deadline_blocks=None):
        cfg = member.cfg
        self.member, self.mpc_epoch, self.board, self.height = member, mpc_epoch, board, height
        self.sleep, self.poll_s = sleep, poll_s
        self.prepare_lock = prepare_lock or contextlib.nullcontext()
        self.deadline_blocks = deadline_blocks or 2 * member.epoch_length
        self.blocks = int(cfg.get("attempt_blocks", 150))
        self.timeout_s = int(cfg.get("setup_timeout_s", 6 * 3600))  # keygen at n = 60 ran 5,639 s
        self.address = str(cfg.get("validator_address", "")).upper()
        self.prepared, self.attempts, self.ready = set(), {}, {}

    def next_attempt(self, topic, phase):
        """This member's first ready round for phase in this run: after any it posted before a
        restart (that round's run may have gone ahead without it, or not at all)."""
        mine = [name.split("-")[2] for name in self.board.get(topic)
                if name.startswith(f"ready-{phase}-") and name.endswith(f"-{self.address}")]
        return max((int(r) for r in mine if r.isdigit()), default=-1) + 1

    def window(self, topic, own, state, seats_height):
        """(start height, None) of the setup window for own's round: the first window starting
        after the latest ready height of every seat holder of the stored seat vector, each item
        verified under its roster key and naming this chain, MPC epoch, boundary, phase and
        round, with this member's manifest and program hashes; else (None, why not)."""
        items, heights = self.board.get(topic), []
        for address, seats in state["seat_vector"]["seats"]:
            if not seats:
                continue
            address = address.upper()
            item = items.get(f"ready-{own['phase']}-{own['attempt']}-{address}")
            pk = self.member.roster_addresses.get(address)
            try:
                good = pk is not None and item["validator_address"] == address \
                    and all(item[k] == own[k] for k in ("chain_id", "epoch", "seats_height", "phase", "attempt")) \
                    and isinstance(item["height"], int) \
                    and SESSION.verify_statement(pk, SESSION.ready_statement(item), item["signature"])
            except (KeyError, TypeError):
                good = False
            if not good:
                return None, f"no ready item for {own['phase']} round {own['attempt']} from {address}"
            for k, what in (("manifest_sha256", "manifest"), ("program_hash", "program hash")):
                if item[k] != own[k]:
                    return None, f"{address}'s {what} for {own['phase']} differs from this member's: not run"
            heights.append(item["height"])
        latest, first = max(heights), seats_height + 2
        w = 0 if latest < first else (latest - first) // self.blocks + 1
        return first + w * self.blocks, None

    def saved(self, epoch):
        """This member's own enroll reply (certificates and statement, nothing secret), kept so a
        restarted daemon can post it again: enroll runs once per MPC epoch."""
        return self.member.epoch_dir(epoch) / "handover-enroll.json"

    def key(self, seats_height):
        m, epoch = self.member, self.mpc_epoch
        topic = handover_topic(m.cfg["chain_id"], seats_height // m.epoch_length)
        deadline, last, posted = self.height() + self.deadline_blocks, "nothing ran", False
        while True:
            state = m.load(epoch)
            stage = state["stage"]
            if stage == "keyed":
                return m.key(state)["public_key"]
            try:
                if stage == "new":
                    reply = m.enroll({"epoch": epoch, "seats_height": seats_height})
                    self.saved(epoch).write_text(json.dumps(reply))
                    continue
                own = json.loads(self.saved(epoch).read_text()) if self.saved(epoch).is_file() else None
                if own is not None and not posted:
                    self.board.put(topic, f"enroll-{m.index}", {k: own[k] for k in SESSION.MANIFEST_FIELDS if k in own})
                    posted = True
                if stage == "enrolled":
                    # its own entry from its own reply: the board's copy of it is not trusted
                    entries = [e for name, e in self.board.get(topic).items()
                               if name.startswith("enroll-") and (own is None or name != f"enroll-{m.index}")]
                    m.install_manifest({"epoch": epoch, "manifest": SESSION.manifest(m.n, entries + [own] * bool(own))})
                    continue
                phases = ["coin"] if stage == "installed" else ["keygen", "a", "b"]
                if tuple(phases) not in self.prepared:
                    self.prepare(topic, phases)
                    continue
                phase = phases[0]
                attempt = self.attempts.setdefault(phase, self.next_attempt(topic, phase))
                name = f"ready-{phase}-{attempt}-{self.address}"
                if name not in self.ready:
                    self.ready[name] = m.ready({"epoch": epoch, "phase": phase, "attempt": attempt})
                    self.board.put(topic, name, self.ready[name])
                start, why = self.window(topic, self.ready[name], state, seats_height)
                if start is None:
                    last = why
                elif self.height() >= start:
                    w = (start - (seats_height + 2)) // self.blocks
                    slot = 2 * (w % SETUP_WINDOWS) + (phase != "coin")
                    self.attempts[phase] = attempt + 1  # a failed run starts a fresh ready round
                    if failed(m.run({"epoch": epoch, "phase": phase, "slot": slot, "timeout_s": self.timeout_s})):
                        last = f"{phase} failed at window {w} (slot {slot})"
                    continue
            except (MEMBER.Refused, ValueError) as e:
                last = f"{type(e).__name__}: {e}"
            if self.height() >= deadline:
                raise HD.HandoverError(f"the incoming keygen for the seats at {seats_height} did not finish: {last}")
            self.sleep(self.poll_s)

    def prepare(self, topic, phases):
        """Compile (its own checkout) and post the attestations; a precompiled member (P2-R75)
        takes the compiling members' attestations from the board and verifies them itself."""
        m, request = self.member, {"epoch": self.mpc_epoch, "phases": phases}
        with self.prepare_lock:
            try:
                reply = m.prepare(request)
            except MEMBER.Refused as e:
                attestations = [a for name, a in self.board.get(topic).items() if name.startswith("attest-")]
                if "no attestations (P2-R75)" not in str(e) or not attestations:
                    raise
                reply = m.prepare({**request, "attestations": attestations})
        if reply.get("attestations"):
            self.board.put(topic, f"attest-{m.index}-{'-'.join(phases)}", reply["attestations"])
        self.prepared.add(tuple(phases))


class BoardHandover:
    """The driver's keygen, authorise, rotate and resubmit for one validator without the relay
    (see the design above). outgoing: its member in the current committee (None for a joiner),
    signing with outgoing_attempt (its MemberAttempt); incoming_setup: its member's IncomingSetup
    in the incoming committee (None for a departing validator)."""

    def __init__(self, board, epoch_length, height, outgoing=None, outgoing_attempt=None, incoming=None,
                 incoming_setup=None, sleep=time.sleep, poll_s=5, deadline_blocks=None):
        self.board, self.length, self.height = board, int(epoch_length), height
        self.outgoing, self.attempt, self.incoming, self.setup = outgoing, outgoing_attempt, incoming, incoming_setup
        self.sleep, self.poll_s = sleep, poll_s
        self.deadline_blocks = deadline_blocks or 2 * self.length
        self.chain_id = (outgoing or incoming).cfg["chain_id"]

    def until(self, what, step):
        """step() until it returns a value other than None; HandoverError after deadline_blocks."""
        deadline, last = self.height() + self.deadline_blocks, None
        while True:
            try:
                out = step()
                if out is not None:
                    return out
            except MEMBER.Refused as e:
                last = str(e)
            if self.height() >= deadline:
                raise HD.HandoverError(f"{what} by block {deadline}{': ' + last if last else ''}")
            self.sleep(self.poll_s)

    def keygen(self, height):
        if self.setup is not None:
            return self.setup.key(height)
        return self.until("no incoming key has a quorum of authorisations on the board",
                          lambda: self.quorum(height // self.length, height))[0]

    def quorum(self, effective, height, new_key=None):
        """(key, authorisations) for a key whose board authorisations this outgoing member's own
        check accepts; entries that do not verify are dropped, not counted against the rest."""
        groups, last = {}, None
        for name, entry in self.board.get(handover_topic(self.chain_id, effective)).items():
            key = entry.get("new_public_key")
            if name.startswith("auth-") and isinstance(key, str) and re.fullmatch(r"[0-9a-f]{3904}", key.lower()):
                groups.setdefault(key.lower(), []).append(entry)
        for key_hex in sorted(groups):
            key = bytes.fromhex(key_hex)
            if new_key is not None and key != new_key:
                continue
            message = SESSION.incoming_authorisation(self.chain_id, effective, key)
            auths, seen = [], set()
            for entry in groups[key_hex]:
                address, sig = str(entry.get("validator_address", "")).upper(), entry.get("signature")
                pk = self.outgoing.roster_addresses.get(address)
                if address in seen or pk is None or not isinstance(sig, str) \
                        or not SESSION.verify_statement(pk, message, sig):
                    continue
                seen.add(address)
                auths.append({"validator_address": address, "signature": sig})
            try:
                self.outgoing.check_incoming_quorum({"seats_height": height, "incoming_authorisations": auths},
                                                    effective, key)
                return key, auths
            except MEMBER.Refused as e:
                last = e
        if last is not None:
            raise last
        return None

    def authorise(self, effective, new_key, height):
        if self.setup is not None:
            auth = self.incoming.authorise({"epoch": self.setup.mpc_epoch, "effective_epoch": effective,
                                            "new_public_key": new_key.hex()})
            self.board.put(handover_topic(self.chain_id, effective), f"auth-{auth['validator_address']}", auth)
        if self.outgoing is None:
            return []  # a joiner signs no rotation
        return self.until("the board holds no quorum of incoming authorisations",
                          lambda: self.quorum(effective, height, new_key))[1]

    def rotate(self, effective, new_key, height, authorisations):
        if self.outgoing is None:
            return
        self.sign(effective, {"type": "rotation", "effective_epoch": effective, "new_public_key": new_key.hex(),
                              "seats_height": height, "incoming_authorisations": authorisations})

    def resubmit(self, effective, new_key, height):
        if self.outgoing is None:
            return
        rid = f"rotation-{effective}"
        if rid in self.outgoing.load(self.attempt.mpc_epoch).get("requests", {}):
            return self.sign(effective, None)  # checked (or signed): its own stored request
        self.rotate(effective, new_key, height, self.authorise(effective, new_key, height))

    def sign(self, effective, request):
        rid = f"rotation-{effective}"
        self.until(f"the rotation {rid} was not signed and submitted",
                   lambda: True if self.attempt.sign(effective, rid, request) else None)


class RelayFreeOps(EpochCheckpoint):
    """The driver's operations in a daemon without the setup relay. Checkpoints go to the
    member in the committee the driver names (roles: [(key id, or a callable giving it, attempt)]);
    a committee this validator is not in is watched on its node. Handover operations go to
    `handover` (BoardHandover); without one the driver pauses and the lag grows until the setup
    relay hands over."""

    def __init__(self, node, attempt, epoch_length, retry_s=60, poll_s=5, sleep=time.sleep, handover=None,
                 roles=None):
        super().__init__(node, attempt, epoch_length, retry_s=retry_s, poll_s=poll_s, sleep=sleep)
        self.handover, self.roles = handover, roles
        if roles is not None:
            self.attempt = self.route

    def route(self, epoch, committee):
        for key_id, attempt in self.roles:
            if (key_id() if callable(key_id) else key_id) == committee:
                return attempt(epoch, committee)
        try:  # not this validator's committee: landed once its node shows the epoch certified
            last = self.node.tower_status().get("last_certified_epoch")
        except Exception:  # noqa: BLE001 - an RPC blip: not shown yet
            return False
        return last is not None and int(last) >= epoch

    def _handover(self, name):
        def op(*args):
            if self.handover is None:
                raise HD.HandoverError("a handover needs the setup relay or a handover board "
                                       "(keygen, incoming authorisations): none is configured")
            return getattr(self.handover, name)(*args)
        return op

    def __getattr__(self, name):
        if name in ("keygen", "authorise", "rotate", "resubmit"):
            return self._handover(name)
        raise AttributeError(name)


def key_of(member, epoch):
    """The member's public key at MPC epoch epoch, or None before its keygen finished."""
    state = member.load(epoch)
    return member.key(state)["public_key"] if state["stage"] == "keyed" else None


class ServingChain(HD.NodeChain):
    """NodeChain through the member serving the driver's committee: the current member, and
    after a handover the incoming one (its stored seats stand in for a pruned boundary)."""

    def __init__(self, serving):
        self.serving = serving

    member = property(lambda self: self.serving()[0])
    mpc_epoch = property(lambda self: self.serving()[1])

    def seats_at(self, height):
        """The driver reads the seats at each boundary before its checkpoint: a boundary the
        serving member kept (BoundaryWatch) answers from the set it kept, as its check does,
        so a node that pruned h since does not cost the epoch."""
        member, epoch = self.serving()
        kept = member.captured(epoch, height) if hasattr(member, "captured") else None
        if kept is not None:
            return member.seats_at(height, kept["validators"])["seats"]
        return super().seats_at(height)


def build_daemon(member, mpc_epoch, metrics, retry_s=30, poll_s=5, rotation_deadline_s=3600, incoming=None,
                 incoming_epoch=None, board=None, prepare_lock=None, sleep=time.sleep, deadline_blocks=None):
    """A TowerCertifier for this validator. member: its member in the current committee at MPC
    epoch mpc_epoch (None for a joiner): the committee is its stored seat vector and key.
    incoming: its member in the next committee at incoming_epoch (mpc_epoch + 1), keyed by a
    relay-free handover through `board`; without a board a seat change pauses (as before).
    deadline_blocks: how long one handover operation tries before the driver pauses (2 E)."""
    length = (member or incoming).epoch_length
    held = {}

    def serving():
        """(member, MPC epoch) of the committee the driver names."""
        driver = held.get("driver")
        if incoming is not None and driver is not None:
            new = key_of(incoming, incoming_epoch)
            if new is not None and driver.committee == HD.key_id(new):
                return incoming, incoming_epoch
        return (member, mpc_epoch) if member is not None else (incoming, incoming_epoch)

    node = ServingChain(serving)
    attempt_log = pathlib.Path(metrics).with_suffix(".attempts.jsonl") if metrics else None  # P2-R96
    roles, out_attempt, setup, seats, committee = [], None, None, None, None
    if member is not None:
        state = member.load(mpc_epoch)
        seats, committee = state["seat_vector"]["seats"], HD.key_id(member.key(state)["public_key"])
        out_attempt = MemberAttempt(member, mpc_epoch, length, node.height, log=attempt_log)
        roles.append((committee, out_attempt))
    if incoming is not None:
        roles.append((lambda: (lambda k: k and HD.key_id(k))(key_of(incoming, incoming_epoch)),
                      MemberAttempt(incoming, incoming_epoch, length, node.height, log=attempt_log)))
        if board is not None:
            setup = IncomingSetup(incoming, incoming_epoch, board, node.height, sleep=sleep, poll_s=poll_s,
                                  prepare_lock=prepare_lock, deadline_blocks=deadline_blocks)
    handover = None if board is None else BoardHandover(
        board, length, node.height, outgoing=member, outgoing_attempt=out_attempt, incoming=incoming,
        incoming_setup=setup, sleep=sleep, poll_s=poll_s, deadline_blocks=deadline_blocks)
    ops = RelayFreeOps(node, None, length, retry_s=retry_s, poll_s=poll_s, sleep=sleep, handover=handover,
                       roles=roles)
    driver = HD.HandoverDriver(node, ops, length, committee_seats=seats, committee=committee,
                               checkpoint_deadline_s=None, rotation_deadline_s=rotation_deadline_s, poll_s=poll_s,
                               sleep=sleep)
    new = None if incoming is None else key_of(incoming, incoming_epoch)
    if new is not None:  # a restart during or after a handover: recover it from member state
        if driver.shows(new):
            driver.committee_seats = incoming.load(incoming_epoch)["seat_vector"]["seats"]
            driver.committee = HD.key_id(new)
        else:
            driver.new_key = new  # keygen ran: never again in this MPC epoch
            rotation = {} if member is None else member.load(mpc_epoch).get("rotation") or {}
            if rotation.get("new_public_key") == new.hex():
                driver.submitted = new  # checked (or signed): one rotation per outgoing key
    elif incoming is None and member is not None and (member.load(mpc_epoch).get("rotation") or {}).get(
            "new_public_key"):
        # a departing validator: the key its rotation names, from its outgoing member's record
        rotation = member.load(mpc_epoch)["rotation"]
        named = bytes.fromhex(rotation["new_public_key"])
        if driver.shows(named):  # handed over: watch the new committee, seated as the chain says
            driver.committee = HD.key_id(named)
            try:
                driver.committee_seats = node.seats_at(int(rotation["effective_epoch"]) * length)
            except Exception:  # noqa: BLE001 - pruned: the next boundary's seats are compared instead
                pass
        else:
            driver.new_key = driver.submitted = named  # checked: resubmit, never another rotation
    held["driver"] = driver

    def prune():  # retention by the member serving the committee (P2-R63 scrubs the old one)
        m, epoch = serving()
        return m.prune({"epoch": epoch})

    daemon = TowerCertifier(node, driver, length, metrics, poll_s=poll_s, sleep=sleep, prune=prune)
    daemon.member, daemon.mpc_epoch = member, mpc_epoch  # for start_member
    daemon.incoming, daemon.incoming_epoch, daemon.serving = incoming, incoming_epoch, serving

    def retire():
        """Gap 4 (P2-R63): the old key's shares go once this member's own node shows the key
        its rotation signed in force; the member decides (scrub when new_key_in_force) and
        refuses until then. Asked each boundary after a signed rotation, never after the scrub.
        Returns the scrubbed files, or None."""
        state = member.load(mpc_epoch)
        if state["stage"] == "scrubbed" or not state.get("rotation_signed"):
            return None
        try:
            return member.scrub({"epoch": mpc_epoch, "when": "new_key_in_force"})["scrubbed"]
        except MEMBER.Refused:
            return None  # not in force on this node yet: kept

    daemon.retire = None if member is None else retire
    # boundary data kept as soon as final, apart from the attempts (started by main)
    daemon.watch = BoundaryWatch(node, [a for _, a in roles], length, poll_s=poll_s)
    return daemon


class FileLock:
    """An exclusive flock on a file, held for a with-block: daemons sharing one host (dev,
    tests) compile one at a time across processes. Each use opens its own descriptor."""

    def __init__(self, path):
        self.path, self.handle = pathlib.Path(path), None

    def __enter__(self):
        import fcntl
        self.handle = open(self.path, "a")
        fcntl.flock(self.handle, fcntl.LOCK_EX)
        return self

    def __exit__(self, *exc):
        import fcntl
        fcntl.flock(self.handle, fcntl.LOCK_UN)
        self.handle.close()


def make_prepare_lock(path):
    return None if not path else FileLock(path)


def make_board(directory, serve=None, peers=""):
    """--board DIR: a FileBoard (a shared or synced directory). With --board-serve HOST:PORT
    the directory holds only this daemon's items, served read-only; --board-peers are read."""
    if not directory:
        if serve:
            raise SystemExit("--board-serve needs --board DIR for this daemon's own items")
        return None
    if not serve:
        return FileBoard(directory)
    host, _, port = serve.rpartition(":")
    board = PeerBoard(directory, peers=[p for p in peers.split(",") if p])
    board.serve(host or "0.0.0.0", int(port))
    return board


def parser():
    ap = argparse.ArgumentParser(description="Plan 2 tower-certifier: one validator's certification daemon")
    ap.add_argument("--config", help="this validator's member.json in the current committee (dytallix finality); "
                                     "omitted for a joining validator")
    ap.add_argument("--mpc-epoch", type=int, default=0)
    ap.add_argument("--incoming-config", help="this validator's member.json for the next committee (handover)")
    ap.add_argument("--incoming-epoch", type=int, default=None, help="its MPC epoch (default --mpc-epoch + 1)")
    ap.add_argument("--board", help="the handover board directory (P2-R81); without it a seat change pauses "
                                    "until the setup relay hands over")
    ap.add_argument("--board-serve", metavar="HOST:PORT",
                    help="no board host: serve this daemon's own board items here, read-only (PeerBoard)")
    ap.add_argument("--board-peers", default="",
                    help="with --board-serve: the other daemons' board URLs, comma-separated")
    ap.add_argument("--metrics", required=True, help="metrics rows (JSON lines) are appended here")
    ap.add_argument("--last-epoch", type=int, default=None)
    ap.add_argument("--retry-s", type=float, default=30)
    ap.add_argument("--poll-s", type=float, default=5)
    ap.add_argument("--prepare-lock", help="daemons sharing one host: a lock file so their compiles take turns")
    ap.add_argument("--rotation-deadline-s", type=float, default=3600,
                    help="how long the driver waits for its handover's rotation to show on chain before it pauses")
    return ap


def main():
    ap = parser()
    a = ap.parse_args()
    if not a.config and not a.incoming_config:
        ap.error("give --config, --incoming-config, or both")
    member = MEMBER.Member(a.config) if a.config else None
    incoming = MEMBER.Member(a.incoming_config) if a.incoming_config else None
    for m in filter(None, (member, incoming)):
        blocks = int(m.cfg.get("attempt_blocks", 150))
        fits = max(0, (m.epoch_length - 2 + blocks - 1) // blocks)
        if fits < 2:  # devnet-local-1: B = 150 > E = 100 left one attempt per epoch (accepted ~20%)
            print(f"tower-certifier: WARNING only {fits} attempt window(s) of {blocks} blocks fit an epoch of "
                  f"{m.epoch_length}: set attempt_blocks below (E - 2) / 2", file=sys.stderr, flush=True)
    daemon = build_daemon(member, a.mpc_epoch if member else None, pathlib.Path(a.metrics), a.retry_s, a.poll_s,
                          incoming=incoming, board=make_board(a.board, a.board_serve, a.board_peers),
                          prepare_lock=make_prepare_lock(a.prepare_lock), rotation_deadline_s=a.rotation_deadline_s,
                          incoming_epoch=a.incoming_epoch if a.incoming_epoch is not None else a.mpc_epoch + 1)
    daemon.watch.start()
    try:
        daemon.start_member(last_epoch=a.last_epoch)
    except NotServing as e:
        print(f"tower-certifier: not serving: {e}", file=sys.stderr, flush=True)
        sys.exit(3)


if __name__ == "__main__":
    main()
