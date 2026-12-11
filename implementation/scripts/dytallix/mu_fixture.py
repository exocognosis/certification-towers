#!/usr/bin/env python3
"""Build the mu-path fixture: the committee reference signer over a tower message.

The committee signer computes mu = SHAKE256(tr || 0x00 0x00 || M, 64)
(mldsa65_ref.message_representative). This signs the certificate message of the
`certificate_valid` public vector with a reference key from a fixed seed and a
zero rnd, and records it. tests/dytallix_wire.rs then checks, in Rust, that the
message equals ours and that the signature is the deterministic pure FIPS 204
(empty context) signature and verifies as one.

Usage: python3 -I scripts/dytallix/mu_fixture.py [OUT]
"""

import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "scripts" / "committee_signing"))
import mldsa65_ref as R  # noqa: E402

VECTORS = REPO / "tests" / "fixtures" / "dytallix" / "tower_vectors.json"
FIXTURE = REPO / "tests" / "fixtures" / "dytallix" / "ref_mu_signature.json"
VECTOR = "certificate_valid"
SEED = bytes(range(32))
RND = bytes(32)
DOMAIN = b"dytallix/checkpoint-certificate/v1"


def certificate_message(chain_id, encoded):
    """Domain, u16be len(chain_id), chain_id, then epoch, height, block_hash, digest
    taken from the encoding (version u8 at 0, fields at 1..81)."""
    cid = chain_id.encode()
    return DOMAIN + len(cid).to_bytes(2, "big") + cid + encoded[1:81]


def build():
    vector = next(v for v in json.loads(VECTORS.read_text()) if v["name"] == VECTOR)
    message = certificate_message(vector["chain_id"], bytes.fromhex(vector["encoded_hex"]))
    key = R.keygen_from_seed(SEED)
    signature, _ = R.sign(key, message, RND)
    return {
        "vector": VECTOR,
        "seed_hex": SEED.hex(),
        "rnd_hex": RND.hex(),
        "message_hex": message.hex(),
        "public_key_hex": key["public_key"].hex(),
        "signature_hex": signature.hex(),
    }


def main(argv):
    out = pathlib.Path(argv[1]) if len(argv) > 1 else FIXTURE
    out.write_text(json.dumps(build(), indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
