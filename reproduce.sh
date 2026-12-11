#!/usr/bin/env bash
# Regenerate every file in results/ and papers/*/numbers.tex from scripts/ and data/.
# Needs Python 3.10+ and numpy (cascade_mc.py only). Takes a few minutes.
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
run per_key_entropy          per_key_entropy.py 50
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
git -C .. diff --stat -- results papers || true
