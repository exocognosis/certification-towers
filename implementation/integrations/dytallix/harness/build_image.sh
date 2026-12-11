#!/bin/bash
# Build the private harness image (dyt-tower-certifier) from this repository's HEAD.
# Needs the e2e base image: run towers/public-hooks node/scripts/run_tower_e2e.py once,
# or `docker build -t dyt-tower-e2e-build` with its DOCKERFILE.
set -euo pipefail
repo="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
cd "$repo"
git archive --format=tar HEAD | docker build -t dyt-tower-certifier -f integrations/dytallix/harness/Dockerfile -
