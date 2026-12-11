"""Plan 2 Task 7 step 5: the handover driver (P2-HAND, P2-R68).

At each tower epoch boundary h = e * E the driver reads the seat vector at h. If it equals
the committee's, the committee certifies e. If not, it hands over, one step at a time:

  1. the incoming committee runs a fresh dealerless keygen (seats at h);
  2. incoming validators holding more than 2/3 of the incoming seats authorise the new key
     with their roster keys (P2-R67);
  3. the outgoing committee signs and submits committee-rotation/v1 with effective_epoch = e,
     the first epoch with the new seats (P2-R68): the old committee can certify no epoch at
     or after e (stale seats, P2-R66);
  4. the driver waits until the chain shows the new key pending (or in force), then the new
     committee certifies every epoch from e on, catching up.

Any failure pauses certification: nothing is certified with stale seats, the lag grows, and
the next boundary tries the handover again, still dated at the change epoch. If the seats
return to the committee's, the old committee resumes.

The driver is an untrusted trigger (B-10): it chooses nothing members don't re-derive and
check on their own nodes. Its operations block and run one after another, so a keygen or a
rotation never overlaps a checkpoint signing. It becomes part of Task 9's daemon.

`chain` reads a node: seats_at(height) -> [[address, seats]], tower_status(), tower_keys().
`ops` acts: checkpoint(epoch, committee, deadline) -> True (landed), "skipped" (past its window,
recorded and passed) or False (retry later), keygen(height) -> new key,
authorise(effective, new_key, height) -> authorisations (signers seated at height only: one
unseated signer refuses the whole request), rotate(effective, new_key, height, authorisations),
resubmit(effective, new_key, height) (members re-send the rotation they signed).
"""
import hashlib
import time

import member as MEMBER


class HandoverError(RuntimeError):
    """A handover step failed; certification pauses."""


def key_id(key):
    return hashlib.sha3_256(key).hexdigest()


class HandoverDriver:
    def __init__(self, chain, ops, epoch_length, committee_seats, committee, checkpoint_deadline_s,
                 rotation_deadline_s, poll_s=60, clock=time.monotonic, sleep=time.sleep):
        self.chain, self.ops, self.length = chain, ops, int(epoch_length)
        self.committee_seats, self.committee = committee_seats, committee
        self.checkpoint_deadline_s, self.rotation_deadline_s = checkpoint_deadline_s, rotation_deadline_s
        self.poll_s, self.clock, self.sleep = poll_s, clock, sleep
        self.next_epoch = None  # the next epoch to certify: a miss is retried, never skipped
        self.change_epoch = None  # the first epoch whose seats differ, while a handover is open
        self.new_key = None  # the incoming key once keygen ran (kept across retries)
        self.submitted = None  # the key the outgoing members signed a rotation to
        self.skipped = []  # epochs whose checkpoint was skipped at its window (h + E), recorded

    def on_boundary(self, epoch):
        """Called once boundary h = epoch * E is final. Returns a report for the lag metric."""
        if self.next_epoch is None:
            self.next_epoch = epoch
        seats = self.chain.seats_at(epoch * self.length)
        if self.change_epoch is not None and self.submitted is None and seats == self.committee_seats:
            # the set returned before any rotation was signed: the old committee resumes
            self.change_epoch, self.new_key = None, None
        if self.change_epoch is None and seats != self.committee_seats:
            self.change_epoch = self.first_change(epoch)
        action, extra = "checkpoint", {}
        if self.change_epoch is not None:
            skipped = []
            if self.submitted is None and self.next_epoch < self.change_epoch:
                # P2-R68: the old committee's epochs before the change land first (retried), or
                # are skipped at their deadline: reported, never blocking the handover
                if self.certify_through(self.change_epoch - 1):
                    skipped = list(range(self.next_epoch, self.change_epoch))
            extra = {"skipped": skipped}
            try:
                self.hand_over()
            except HandoverError as e:
                return self.report(epoch, "paused", reason=str(e), **extra)
            action = "handover"
        stopped = self.certify_through(epoch)
        if stopped:
            return self.report(epoch, "paused", reason=stopped, **extra)
        return self.report(epoch, action, **extra)

    def first_change(self, epoch):
        """The first epoch from next_epoch on whose seats differ from the committee's."""
        for k in range(self.next_epoch, epoch + 1):
            if self.chain.seats_at(k * self.length) != self.committee_seats:
                return k
        return epoch

    def hand_over(self):
        effective, height = self.change_epoch, self.change_epoch * self.length
        if self.new_key is None:
            self.new_key = self.ops.keygen(height)
        if not self.shows(self.new_key):
            if self.submitted == self.new_key:
                # members sign one rotation per outgoing key: re-submit what they signed
                self.ops.resubmit(effective, self.new_key, height)
            else:
                authorisations = self.ops.authorise(effective, self.new_key, height)
                self.submitted = self.new_key  # from here the old key cannot certify e or later
                self.ops.rotate(effective, self.new_key, height, authorisations)
            deadline = self.clock() + self.rotation_deadline_s
            while not self.shows(self.new_key):
                if self.clock() >= deadline:
                    raise HandoverError(f"the rotation to {key_id(self.new_key)[:16]}.. is not pending on "
                                        f"the chain {self.rotation_deadline_s} s after submission")
                self.sleep(self.poll_s)
        # the incoming committee holds the seats it was keyed for, at the change epoch, and is
        # named by its key id (ops maps it to that committee's service)
        self.committee_seats = self.chain.seats_at(height)
        self.committee = key_id(self.new_key)
        self.next_epoch, self.change_epoch, self.new_key, self.submitted = effective, None, None, None

    def shows(self, key):
        keys = self.chain.tower_keys()
        pending = keys.get("pending")
        return keys.get("current_key_id_hex", "").lower() == key_id(key) or \
            (isinstance(pending, dict) and str(pending.get("key_id_hex", "")).lower() == key_id(key))

    def certify_through(self, epoch):
        """Certify next_epoch .. epoch in order; stop at the first that cannot be. Returns the
        reason it stopped, or None."""
        while self.next_epoch <= epoch:
            k = self.next_epoch
            head = getattr(self.chain, "height", None)
            try:
                past = head is not None and head() >= (k + 1) * self.length
            except Exception:  # noqa: BLE001 - an RPC blip: not known to be past, so try it
                past = False
            if past:
                # past its window: it can no longer be certified, and nodes prune below their
                # evidence window, so its data is not read: recorded as skipped
                self.skipped.append(k)
                self.next_epoch = k + 1
                continue
            if self.chain.seats_at(k * self.length) != self.committee_seats:
                self.change_epoch = k  # handed over at the next boundary, dated k
                return f"seats at epoch {k} differ from the committee's: a handover is due"
            try:
                deadline = None if self.checkpoint_deadline_s is None else self.clock() + self.checkpoint_deadline_s
                landed = self.ops.checkpoint(k, self.committee, deadline)  # None: the op keeps its own window
            except Exception as e:  # a member refusal or a transport error: pause, retry later
                return f"checkpoint {k} failed: {type(e).__name__}: {e}"
            if landed == "skipped":  # past its window (Task 9: retried until h + E): recorded
                self.skipped.append(k)
            elif landed is not True:
                return f"checkpoint {k} did not land by its deadline"
            self.next_epoch = k + 1
        return None

    def report(self, epoch, action, **extra):
        last = self.chain.tower_status().get("last_certified_epoch")
        return {"epoch": epoch, "action": action, "lag_epochs": epoch - (last if last is not None else -1),
                **extra}


class NodeChain:
    """The driver's chain view, through a member's own checked node readers (member.Member):
    seats_at uses its seats_at (floor rule at its S), the tower reads its fail-closed ones."""

    def __init__(self, member, mpc_epoch=0):
        self.member, self.mpc_epoch = member, mpc_epoch

    def seats_at(self, height):
        """The seat vector at height. A node prunes below its evidence window (about 45 blocks
        on the devnet); if it pruned height = e * E but this member already checked tower-e, its
        check compared the seats at e * E with the committee's stored ones and refused any change
        (P2-R66), so those stored seats stand in (step-5 dry run: a daemon restarted mid-epoch)."""
        try:
            return self.member.seats_at(height)["seats"]
        except MEMBER.Refused as e:
            state = self.member.load(self.mpc_epoch)
            checked = f"tower-{height // self.member.epoch_length}" in state.get("requests", {})
            if "is not available" in str(e) and checked and height % self.member.epoch_length == 0:
                return state["seat_vector"]["seats"]
            raise

    def height(self):
        return int(self.member.rpc("status")["sync_info"]["latest_block_height"])

    def tower_status(self):
        return self.member.tower_status()

    def tower_keys(self):
        return self.member.tower_keys()
