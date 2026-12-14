#!/usr/bin/env bash
# Regenerate every file in results/ and papers/*/numbers.tex from scripts/ and data/.
# Needs Python 3.10+ and numpy (cascade_mc.py only). Takes a few minutes.
# The Lean axiom audits need a Lean toolchain and are run separately (see README).
set -euo pipefail
cd "$(dirname "$0")/scripts"
out=../results
run() { local name=$1; shift; echo "== $name"; python3 -I "$@" > "$out/$name.txt"; }

python3 -I paper_numbers.py --tex >/dev/null
cp ../papers/full/numbers.tex ../papers/short/numbers.tex
run paper_numbers            paper_numbers.py
run new_results              new_results.py
run cascade_mc               cascade_mc.py
run hypercontractive_compare hypercontractive_compare.py
run per_key_entropy          per_key_entropy.py 200 --seed 0
run lean_counts              lean_counts.py
run pooled_acceptance        pooled_acceptance.py ../data/acceptance-pooled/attempts.csv
run deadline_abort           deadline_abort.py
run cadence_model            cadence_model.py
run prover_profile           prover_profile.py
run desktop_night            desktop_night.py ../data/desktop-2026-10-20
run scale_model              scale_model.py ../data/desktop-2026-10-20 ../data/gate-fleet
run rehearsal_numbers        rehearsal_numbers.py \
  --run base:0:../data/gate-rehearsal/night-n15-24cert-2026-11-08 \
  --run d50:50:../data/gate-rehearsal/delay50-n15-24cert-2026-11-08 \
  --run d50s4:50:../data/gate-rehearsal/delay50-s4-n15-24cert-2026-11-09 \
  --run gate24:49.7:../data/gate-fleet/gate24 \
  --run gate63:49.7:../data/gate-fleet/gate63
# Live-chain verdicts recompute from the published status trails
gv=../implementation/scripts/gate/gate_verdict.py
echo "== gate verdicts"
python3 -I $gv --epoch 8200 --need 24 --json ../data/gate-fleet/gate4/devnet-status.jsonl > ../data/gate-fleet/gate4/verdict-need24.json
python3 -I $gv --epoch 5500 --need 15 --json ../data/gate-fleet/gate48/devnet-status.jsonl > ../data/gate-fleet/gate48/verdict-need15.json
git -C .. diff --stat -- results papers data || true
