#!/bin/bash
# Build the private harness image (dyt-tower-certifier) from this repository's HEAD.
# Needs the e2e base image: run towers/public-hooks node/scripts/run_tower_e2e.py once,
# or `docker build -t dyt-tower-e2e-build` with its DOCKERFILE.
set -euo pipefail
# The implementation root is three levels up; in certification-towers it is the implementation/
# subdirectory, so archive that tree (committed HEAD, not the working tree).
impl="$(cd "$(dirname "$0")/../../.." && pwd)"
ctx="$(mktemp -d "${TMPDIR:-/tmp}/towers-image.XXXXXX")"
trap 'rm -rf "$ctx"' EXIT
(cd "$impl" && git archive --format=tar HEAD) | tar -x -C "$ctx"  # from a subdirectory: that tree only
docker build -t dyt-tower-certifier -f "$ctx/integrations/dytallix/harness/Dockerfile" "$ctx"
