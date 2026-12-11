#!/bin/bash
# Build the private harness image (dyt-tower-certifier) from this repository's HEAD.
# Needs the e2e base image: run towers/public-hooks node/scripts/run_tower_e2e.py once,
# or `docker build -t dyt-tower-e2e-build` with its DOCKERFILE.
set -euo pipefail
# The implementation root is three levels up; in certification-towers it is the implementation/
# subdirectory, so archive that tree (committed HEAD, not the working tree).
impl="$(cd "$(dirname "$0")/../../.." && pwd)"
prefix="$(git -C "$impl" rev-parse --show-prefix)"
git -C "$impl" archive --format=tar "HEAD:${prefix%/}" | docker build -t dyt-tower-certifier -f integrations/dytallix/harness/Dockerfile -
