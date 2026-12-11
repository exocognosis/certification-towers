"""The session every member derives for itself (Task 5 step 2, P2-SIG, P2-R45, P2-R55).

A member trusts no relayed session value it can compute: the seat map comes from the floor
rule over the validator powers, addresses from the pinned roster, ports from the configured
range (session_ports in member.py). What a member cannot compute is another member's fresh
per-epoch TLS certificates; those are authenticated by an enroll statement the other member
signs with its roster key, whose public key the roster pins.

The roster key is the P2-R50 key. Statements here carry their own domain tag, so they can
never be confused with the incoming-quorum statements of Task 7. Signatures are ML-DSA-65
(Sign_internal of mldsa65_ref, which the Rust reference cross-checks byte for byte).
"""
import hashlib
import json
import os
import pathlib

import mldsa65_ref as R

STATEMENT_TAG = "dytallix-tower/committee-enroll/v1"
INCOMING_TAG = "dytallix-incoming-key/v1"
PROGRAM_TAG = "dytallix-tower/program-hash/v1"


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def load_roster(path):
    """{validator_index: (address, roster public key bytes)} from a roster file."""
    doc = json.loads(pathlib.Path(path).read_text())
    roster = {}
    for e in doc["validators"]:
        v = e["validator_index"]
        if not isinstance(v, int) or v < 0 or v in roster:
            raise ValueError(f"roster entry {v!r} is not a fresh validator index")
        pk = bytes.fromhex(e["roster_public_key"])
        if len(pk) != 1952:
            raise ValueError(f"roster key of validator {v} is {len(pk)} bytes, not an ML-DSA-65 key")
        roster[v] = (str(e["address"]), pk)
    return roster


def load_roster_addresses(path):
    """{validator address (upper hex): roster public key} for the roster entries that name a
    validator_address (P2-R67: incoming authorisations are checked by address)."""
    doc = json.loads(pathlib.Path(path).read_text())
    out = {}
    for e in doc["validators"]:
        if "validator_address" not in e:
            continue
        a = e["validator_address"]
        if not isinstance(a, str) or not a or a.upper() in out:
            raise ValueError(f"roster validator_address {a!r} is not a fresh address")
        key = bytes.fromhex(e["roster_public_key"])
        if key in out.values():  # one signature would count for two validators' seats
            raise ValueError(f"one roster key is pinned under two validator addresses ({a})")
        out[a.upper()] = key
    return out


def incoming_authorisation(chain_id, effective_epoch, new_key):
    """P2-R67: what an incoming validator signs with its roster key to authorise the new
    committee key: dytallix-incoming-key/v1 over the chain id, the effective epoch and the
    key's SHA3-256, canonical JSON (never a vote's or an enroll statement's bytes)."""
    return canonical({"tag": INCOMING_TAG, "chain_id": chain_id, "effective_epoch": int(effective_epoch),
                      "new_key_sha3": hashlib.sha3_256(new_key).hexdigest()})


REANCHOR_DOMAIN = b"core/re-anchor/v2"
REKEY_AUTH_DOMAIN = b"core/re-key-authorisation/v1"


def _put16(value):
    if len(value) > 0xFFFF:
        raise ValueError(f"field of {len(value)} bytes exceeds the u16 length prefix")
    return len(value).to_bytes(2, "big") + value


def reanchor_message(chain_id, epoch, previous_key_id, new_public_key):
    """Rule 4 / rule rekey: the bytes a re-key block carries, byte-equal to the SDK's
    `pos::message::reanchor_message` (domain, u16-prefixed chain, u64 BE e', the lost key's
    SHA3-256 identifier, u16-prefixed new key)."""
    if len(previous_key_id) != 32:
        raise ValueError("the lost key's identifier is 32 bytes")
    return (REANCHOR_DOMAIN + _put16(chain_id.encode()) + int(epoch).to_bytes(8, "big")
            + bytes(previous_key_id) + _put16(bytes(new_public_key)))


def rekey_authorisation_message(chain_id, epoch, run_id, new_public_key):
    """Rule rekey, provenance: what a seat holder of e''s committee signs, byte-equal to the SDK's
    `pos::message::rekey_authorisation_message` (domain, u16-prefixed chain, u64 BE e', the
    32-byte run identifier, u16-prefixed new key)."""
    if len(run_id) != 32:
        raise ValueError("the run identifier is 32 bytes")
    return (REKEY_AUTH_DOMAIN + _put16(chain_id.encode()) + int(epoch).to_bytes(8, "big")
            + bytes(run_id) + _put16(bytes(new_public_key)))


def rekey_authorisation_payload(statement, holder, signature):
    """One authorisation as the re-key block carries it: the statement, the holder's position in
    e''s seat table (u32 BE) and its signature (u16-prefixed); parsed by the SDK's verify_rekey."""
    return bytes(statement) + int(holder).to_bytes(4, "big") + _put16(bytes(signature))


def program_statement(chain_id, mpc_epoch, program, rho, digest):
    """P2-R75: what a compiling member signs with its roster key for a program it compiled:
    the chain, the MPC epoch, the program name, rho (which fixes the compiled-in A; None for
    the coin program) and the program hash, canonical JSON."""
    return canonical({"tag": PROGRAM_TAG, "chain_id": chain_id, "epoch": int(mpc_epoch), "program": program,
                      "rho": rho, "hash": digest})


def load_roster_key(path):
    seed = bytes.fromhex(pathlib.Path(path).read_text().strip())
    if len(seed) != 32:
        raise ValueError("a roster key file holds a 32-byte seed in hex")
    return R.keygen_from_seed(seed)


def derive_session(allocation, roster, chain_id, ports):
    """Canonical session bytes and their SHA-256 hex. Equal on every honest member that has the
    same validator set, seat count, roster, chain id and port range."""
    session = {"chain_id": chain_id, "n": sum(len(a) for a in allocation), "ports": list(ports),
               "validators": [{"validator_index": v, "parties": list(parties),
                               "address": roster[v][0], "roster_public_key": roster[v][1].hex()}
                              for v, parties in enumerate(allocation)]}
    canon = canonical(session)
    return canon, hashlib.sha256(canon).hexdigest()


def statement(chain_id, epoch, validator_index, parties, address, fingerprints):
    """What a member signs at enroll: its parties, address and certificate fingerprints."""
    return canonical({"tag": STATEMENT_TAG, "chain_id": chain_id, "epoch": int(epoch),
                      "validator_index": int(validator_index), "parties": list(parties),
                      "address": address, "fingerprints": {str(p): fingerprints[str(p)] for p in parties}})


READY_TAG = "dytallix-tower/setup-ready/v1"
READY_FIELDS = ("chain_id", "epoch", "seats_height", "validator_address", "phase", "attempt", "height",
                "manifest_sha256", "program_hash")


def ready_statement(item):
    """What an incoming member signs with its roster key once a setup phase is compiled
    (relay-free keygen): the phase's attempt, its node's height and its manifest and program
    hashes, under the change boundary and MPC epoch. Canonical JSON with its own tag."""
    return canonical({"tag": READY_TAG, **{k: item[k] for k in READY_FIELDS}})


MANIFEST_FIELDS = ("validator_index", "address", "parties", "certs", "statement_sig")


def manifest(n, replies):
    """The manifest from members' enroll replies, as the relay and every relay-free member
    build it (same bytes, so the same manifest_sha256): each reply's relayed fields, in party
    order. ValueError unless the replies cover parties 0..n-1. The members' install-manifest
    verifies every entry (roster statement, floor rule); this only assembles."""
    out = {"n": n, "members": sorted(({k: r[k] for k in MANIFEST_FIELDS if k in r} for r in replies),
                                     key=lambda e: e["parties"][0])}
    covered = sorted(p for e in out["members"] for p in e["parties"])
    if covered != list(range(n)):
        raise ValueError(f"the members' seats cover {covered}, not 0..{n - 1}")
    return out


def sign_statement(key, message):
    sig, _ = R.sign(key, message, os.urandom(32))
    return sig.hex()


def verify_statement(public_key, message, sig_hex):
    try:
        return R.verify(public_key, message, bytes.fromhex(sig_hex))
    except (ValueError, IndexError, TypeError):
        return False
