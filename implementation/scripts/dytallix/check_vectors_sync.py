#!/usr/bin/env python3
"""Check that the copied Dytallix tower vectors match the public file byte for byte.

Usage: python3 -I scripts/dytallix/check_vectors_sync.py [--strict] [PUBLIC_VECTORS]

The public path comes from the argument, else $DYTALLIX_TOWER_VECTORS, else
the protocol-types testdata in $DYTALLIX_REPO (default
~/Developer/DytallixHQ/dytallix). Until Towers plan 1 merges, main has no
tower_vectors.json, so the default SKIPs: set DYTALLIX_REPO to the
towers-public-hooks checkout to check drift. Exit 0: identical. Exit 1: drift. Exit 2: the
public file is missing (skip, not a failure). With --strict (for CI) a missing
public file is a failure: exit 1.
"""

import os
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
FIXTURE = REPO / "tests" / "fixtures" / "dytallix" / "tower_vectors.json"
DEFAULT_REPO = pathlib.Path.home() / "Developer" / "DytallixHQ" / "dytallix"
VECTORS = pathlib.Path("node") / "crates" / "protocol-types" / "testdata" / "tower_vectors.json"


def public_path(argv, environ):
    if len(argv) > 1:
        return pathlib.Path(argv[1])
    if environ.get("DYTALLIX_TOWER_VECTORS"):
        return pathlib.Path(environ["DYTALLIX_TOWER_VECTORS"])
    return pathlib.Path(environ.get("DYTALLIX_REPO") or DEFAULT_REPO) / VECTORS


def check(public, fixture=FIXTURE, strict=False):
    if not public.is_file():
        if strict:
            print(f"FAIL: public vectors not found: {public}")
            return 1
        print(f"SKIP: public vectors not found: {public}")
        return 2
    if public.read_bytes() == fixture.read_bytes():
        print(f"OK: {fixture.relative_to(REPO)} matches {public}")
        return 0
    print(f"DRIFT: {fixture.relative_to(REPO)} differs from {public}")
    return 1


def main(argv=None, environ=None):
    argv = sys.argv if argv is None else argv
    environ = os.environ if environ is None else environ
    strict = "--strict" in argv[1:]
    argv = [a for a in argv if a != "--strict"]
    return check(public_path(argv, environ), strict=strict)


if __name__ == "__main__":
    sys.exit(main())
