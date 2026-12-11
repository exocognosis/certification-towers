#!/bin/sh
# Measures what one MP-SPDZ round costs at one-way delays of 0, 10, 25 and
# 50 ms on loopback. Run it as yourself, not as root:
#
#   ./sweep.sh <MP-SPDZ dir> [results file] [protocol]
#
# It calls sudo (asking for your password once) to set each delay with
# loopback_delay.sh, which touches only TCP ports 15000-15999 on lo0, and it
# removes the delay when it finishes or is interrupted. Close other MPC runs
# that use those ports first.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
MPSPDZ=${1:?usage: ./sweep.sh <MP-SPDZ dir> [results file] [protocol]}
OUT=${2:-round_cost.jsonl}
PROTOCOL=${3:-atlas-party.x}
trap 'sudo "$HERE/loopback_delay.sh" off' EXIT INT TERM
sudo -v
for ms in 0 10 25 50; do
    if [ "$ms" = 0 ]; then
        sudo "$HERE/loopback_delay.sh" off
    else
        sudo "$HERE/loopback_delay.sh" on "$ms"
    fi
    python3 "$HERE/measure_round_cost.py" --mpspdz "$MPSPDZ" --delay-ms "$ms" --protocol "$PROTOCOL" --results "$OUT"
done
python3 "$HERE/measure_round_cost.py" --analyze --results "$OUT"
