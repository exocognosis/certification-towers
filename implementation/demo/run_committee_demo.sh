#!/usr/bin/env bash
#
# One-command local demo of committee signing, the system measured in the papers.
#
# What it runs (real, not a stand-in):
#   - a 3-seat committee (n = 2t+1, t = 1) on this machine, MP-SPDZ ATLAS (semi-honest),
#   - dealerless key generation inside the MPC (no party ever holds the key),
#   - ML-DSA-65 signing inside the MPC, rejection sampling included, on a checkpoint message,
#   - certificate assembly and `latagg-checkpoint verify`,
#   - an independent check with RustCrypto `ml-dsa` (not this project's verifier),
#   - a tampered certificate and a tampered message, both of which must be rejected.
#
# What it is not: not multi-host, not malicious-with-abort (pass --protocol
# malicious-atlas-party.x to the runner for that), not on a live chain, and all three
# members run on one host, so this operator sees every member.
#
# Needs: Rust (rust-toolchain.toml), Python 3, and an MP-SPDZ build at the pinned commit
# with atlas-party.x (see README.md, "Build"). MP_SPDZ_ROOT must point at it. The runner
# copies the signing program into MP_SPDZ_ROOT/Programs/Source and compiles it there.
#
#   MP_SPDZ_ROOT=/path/to/MP-SPDZ ./demo/run_committee_demo.sh
#
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${MP_SPDZ_ROOT:?set MP_SPDZ_ROOT to an MP-SPDZ build with atlas-party.x}"
[ -x "$MP_SPDZ_ROOT/atlas-party.x" ] || { echo "no atlas-party.x in $MP_SPDZ_ROOT" >&2; exit 2; }
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$REPO/target}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/committee-demo.XXXXXX")"
CLI="$CARGO_TARGET_DIR/debug/latagg-checkpoint"

echo "[1/5] Building latagg-checkpoint and the reference CLI"
( cd "$REPO" && cargo build --quiet --all-features --bin latagg-checkpoint --bin committee_signing_reference )

echo "[2/5] Committee of 3 seats: dealerless key, then sign checkpoint (epoch 1, height 100)"
cat > "$WORK/checkpoint.json" <<'JSON'
{"chain_id": "demo-chain", "epoch": 1, "height": 100,
 "block_hash": "1111111111111111111111111111111111111111111111111111111111111111",
 "validator_set_hash": "2222222222222222222222222222222222222222222222222222222222222222"}
JSON
python3 "$REPO/scripts/committee_signing/run_committee_signing.py" \
    --mpspdz "$MP_SPDZ_ROOT" --parties 3 --dealerless --mode random \
    --checkpoint "$WORK/checkpoint.json" --certificate-out "$WORK/certificate.hex" \
    --report "$WORK/report.json"

PK="$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["public_key"])' "$WORK/report.json")"
python3 - "$WORK" <<'PY'
import json, sys, pathlib
w = pathlib.Path(sys.argv[1]); r = json.loads((w / "report.json").read_text())
(w / "params.json").write_text(json.dumps({"public_key_hex": r["public_key"], "message_hex": r["message_hex"]}))
(w / "sign-stdout.json").write_text(json.dumps({"signature_hex": r["signature"]}))
print(f"  attempts: {len(r['attempts'])}, signature: {r['signature_bytes']} bytes, "
      f"python verify: {r['python_verify']}, reference CLI verify: {r['rustcrypto_verify']}")
PY

echo "[3/5] latagg-checkpoint verify on the certificate"
"$CLI" verify --certificate "@$WORK/certificate.hex" --public-key "$PK"

echo "[4/5] A tampered certificate (one byte of the signature flipped) must be rejected"
python3 - "$WORK" <<'PY'
import sys, pathlib
p = pathlib.Path(sys.argv[1]); c = bytearray.fromhex((p / "certificate.hex").read_text().strip())
c[-100] ^= 0x01
(p / "certificate-tampered.hex").write_text(c.hex() + "\n")
PY
if "$CLI" verify --certificate "@$WORK/certificate-tampered.hex" --public-key "$PK"; then
    echo "FAIL: tampered certificate accepted" >&2; exit 1
fi
echo "  tampered certificate rejected"

echo "[5/5] Independent verifier (RustCrypto ml-dsa) on the raw signature; tampered message rejected"
( cd "$REPO/demo/verify_signature" && cargo run --quiet -- "$WORK" )

echo
echo "PASS. Work directory with the certificate and report: $WORK"
