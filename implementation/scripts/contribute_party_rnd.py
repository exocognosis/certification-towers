#!/usr/bin/env python3
"""Apply one signer's secret rnd contribution to its MPC input file.

Blind exact-mask runs (`run_small_distributed_aggregation.py --rnd-mode
party-contributed`) do not let the dealer or the orchestrator choose or see the
FIPS 204 signing randomness `rnd`. The dealer's `rnd` shares XOR to zero. Each
signer then runs this script on its own `Input-P{p}-0` file. The script XORs 32
fresh random bytes into the `rnd` share (input values 32 to 63, after the 32
`K`-share values), so the MPC reconstructs `rnd` as the XOR of all
contributions. `rnd` is uniform if at least one signer's contribution is.

The contribution is kept in a signer-private file, so every attempt of one
signing session uses the same `rnd`, as FIPS 204 requires. The script never
prints or logs it. On a single host this is separation by process and code
path, not by machine.
"""

import argparse
import os
import secrets
import sys
from pathlib import Path

K_BYTES = 32
RND_BYTES = 32


def load_or_create_contribution(secret_file):
    """Return this signer's 32-byte contribution, creating it on first use."""
    path = Path(secret_file)
    if path.exists():
        contribution = path.read_bytes()
        if len(contribution) != RND_BYTES:
            raise ValueError(f"{path} does not hold a {RND_BYTES}-byte contribution")
        return contribution
    path.parent.mkdir(parents=True, exist_ok=True)
    contribution = secrets.token_bytes(RND_BYTES)
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(descriptor, "wb") as handle:
        handle.write(contribution)
    return contribution


def apply_contribution(input_file, contribution):
    """XOR the contribution into the rnd-share values of one input file."""
    path = Path(input_file)
    values = [int(token) for token in path.read_text(encoding="utf-8").split()]
    if len(values) < K_BYTES + RND_BYTES:
        raise ValueError(f"{path} has {len(values)} values; expected at least 64")
    if any(value < 0 or value > 255 for value in values[: K_BYTES + RND_BYTES]):
        raise ValueError(f"{path} has K or rnd share values outside 0..255")
    for index in range(RND_BYTES):
        values[K_BYTES + index] ^= contribution[index]
    path.write_text(" ".join(str(value) for value in values) + "\n", encoding="utf-8")
    os.chmod(path, 0o600)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--input-file", required=True)
    parser.add_argument("--secret-file", required=True)
    args = parser.parse_args(argv)
    try:
        apply_contribution(args.input_file, load_or_create_contribution(args.secret_file))
    except (OSError, ValueError) as error:
        print(f"contribute_party_rnd: {error}", file=sys.stderr)
        return 2
    print("rnd contribution applied")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
