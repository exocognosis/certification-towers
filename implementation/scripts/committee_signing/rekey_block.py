#!/usr/bin/env python3
"""Rule rekey, the producer: assemble the payloads a re-key block carries.

When epoch e's key is lost before its rotation, the committee of the first index e' > e the
chain has not closed sets up a key and its members each return an `authorise-rekey` reply
(member.py). This module checks those replies exactly as the SDK's `verify_rekey` will, and
outputs the block's payloads: one re-anchor message, then the authorisations of the one run
that more than t of the 2t + 1 seats named. It refuses rather than emit a block the verifier
would refuse, so a proposer never spends a commit on an invalid re-key block.

What it does not do: decide that a key is lost, pick e' (the caller passes it; the verifier
checks that it is the first unclosed index), or submit the block (chain-specific).

    python3 rekey_block.py --chain-id C --effective-epoch E --lost-key-hex-file old.hex \
        --new-key-hex-file new.hex --seats seats.json --roster roster.json \
        --authorisations replies.json > payloads.json
"""
import argparse
import hashlib
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import session as SESSION  # noqa: E402

_HOLDER = 4


class RekeyError(ValueError):
    pass


def parse_payload(payload):
    """(statement, holder, signature) of one authorisation payload, or RekeyError."""
    d = SESSION.REKEY_AUTH_DOMAIN
    if not payload.startswith(d):
        raise RekeyError("not a re-key authorisation")
    i = len(d)

    def take16(i):
        if i + 2 > len(payload):
            raise RekeyError("truncated")
        n = int.from_bytes(payload[i:i + 2], "big")
        if i + 2 + n > len(payload):
            raise RekeyError("truncated")
        return i + 2 + n

    i = take16(i) + 8 + 32
    i = take16(i)
    statement = payload[:i]
    if i + _HOLDER > len(payload):
        raise RekeyError("truncated")
    holder = int.from_bytes(payload[i:i + _HOLDER], "big")
    end = take16(i + _HOLDER)
    if end != len(payload):
        raise RekeyError("trailing bytes")
    return statement, holder, payload[i + _HOLDER + 2:end]


def build(chain_id, effective_epoch, lost_key, new_key, seats, roster, replies):
    """Payloads (bytes) of the re-key block, or RekeyError.

    seats: e''s seat table, [[address, seats], ...] in the order the verifier indexes holders.
    roster: {address: roster public key bytes}. replies: authorise-rekey replies.
    """
    holders = [str(a).upper() for a, _ in seats]
    weight = [int(w) for _, w in seats]
    total = sum(weight)
    if total <= 0 or len(set(holders)) != len(holders):
        raise RekeyError("bad seat table")
    by_run = {}
    for reply in replies:
        payload = bytes.fromhex(reply["payload"])
        statement, holder, signature = parse_payload(payload)
        if holder >= len(holders):
            raise RekeyError(f"holder {holder} is outside the seat table")
        address = holders[holder]
        run_id = bytes.fromhex(reply["run_id"])
        want = SESSION.rekey_authorisation_message(chain_id, effective_epoch, run_id, new_key)
        if statement != want:
            raise RekeyError(f"{address}'s authorisation names another chain, index, run or key")
        key = roster.get(address)
        if key is None or not SESSION.verify_statement(key, statement, signature.hex()):
            raise RekeyError(f"{address}'s authorisation does not verify")
        by_run.setdefault(run_id, {})[holder] = payload
    passing = [(run, got) for run, got in by_run.items() if 2 * sum(weight[h] for h in got) > total]
    if len(passing) != 1:
        best = max((sum(weight[h] for h in got) for got in by_run.values()), default=0)
        raise RekeyError("two runs each hold more than half the seats" if passing else
                         f"authorisations hold {best} of {total} seats; more than half needed")
    lost_id = hashlib.sha3_256(lost_key).digest()
    run, got = passing[0]
    return [SESSION.reanchor_message(chain_id, effective_epoch, lost_id, new_key)] + \
        [got[h] for h in sorted(got)]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--chain-id", required=True)
    ap.add_argument("--effective-epoch", type=int, required=True)
    ap.add_argument("--lost-key-hex-file", type=pathlib.Path, required=True)
    ap.add_argument("--new-key-hex-file", type=pathlib.Path, required=True)
    ap.add_argument("--seats", type=pathlib.Path, required=True, help="JSON [[address, seats], ...]")
    ap.add_argument("--roster", type=pathlib.Path, required=True,
                    help="JSON {validators: [{validator_address, roster_public_key}]}")
    ap.add_argument("--authorisations", type=pathlib.Path, required=True,
                    help="JSON list of member authorise-rekey replies")
    args = ap.parse_args()
    roster = {e["validator_address"].upper(): bytes.fromhex(e["roster_public_key"])
              for e in json.loads(args.roster.read_text())["validators"]}
    try:
        payloads = build(args.chain_id, args.effective_epoch,
                         bytes.fromhex(args.lost_key_hex_file.read_text().strip()),
                         bytes.fromhex(args.new_key_hex_file.read_text().strip()),
                         json.loads(args.seats.read_text()), roster,
                         json.loads(args.authorisations.read_text()))
    except (RekeyError, ValueError, KeyError) as e:
        raise SystemExit(f"refused: {e}")
    print(json.dumps([p.hex() for p in payloads], indent=1))


if __name__ == "__main__":
    main()
