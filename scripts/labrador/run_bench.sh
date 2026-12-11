#!/usr/bin/env bash
# LaBRADOR re-estimate at the cascade-domination norm limits.
#
# Runs, inside a throwaway linux/amd64 container (no network, Lemur+ clone and
# inputs mounted read-only):
#   1. reestimate.py  -> feasibility.json, candidates.tsv  (Lemur+'s init_proof mirror)
#   2. Lemur+'s C shape benchmark `lemur_plus_shape --candidate ...` on every
#      feasible row, REPS times each -> bench_raw.tsv, results.tsv (medians)
#
#   ./run_bench.sh LEMUR_PLUS_DIR SIMDE_DIR PORT_DIR OUT_DIR [REPS]
#
# LEMUR_PLUS_DIR: clone of https://github.com/dingdangdangwhx/Lemur-plus at 8b9b1be.
# SIMDE_DIR:      clone of https://github.com/simd-everywhere/simde at tag v0.8.2.
# PORT_DIR:       docs/research/contraction-hypothesis (lemur_multihop_*.json).
# LaBRADOR's C backend needs AVX-512 (BW/VBMI/VBMI2/VNNI/VAES). Without it
# (Rosetta 2 exposes only AVX2; Zen 3 has none) the build force-includes
# avx512_compat/lab_avx512_compat.h, which maps the AVX-512 intrinsics onto
# SIMDe. The AVX2 assembly NTT runs natively. Proof sizes are unaffected
# (the bench proves and verifies; published one-hop sizes must match);
# timings are emulation timings. Set NATIVE_AVX512=1 on a real AVX-512 host
# to build with Lemur+'s own flags instead.
set -euo pipefail
LP=$(cd "$1" && pwd); SIMDE=$(cd "$2" && pwd); PORT=$(cd "$3" && pwd)
mkdir -p "$4"; OUT=$(cd "$4" && pwd)
REPS=${5:-5}; NATIVE_AVX512=${NATIVE_AVX512:-0}
HERE=$(cd "$(dirname "$0")" && pwd)
COMMIT=8b9b1beb246113ff5fcee26cf52f197f5231dfbb
[ "$(git -C "$LP" rev-parse HEAD)" = "$COMMIT" ] || { echo "Lemur+ clone not at $COMMIT"; exit 2; }

docker run --rm --platform linux/amd64 --network none \
  -v "$LP":/lp:ro -v "$SIMDE":/simde:ro -v "$PORT":/port:ro -v "$HERE":/kit:ro -v "$OUT":/out \
  -e REPS="$REPS" -e NATIVE_AVX512="$NATIVE_AVX512" gcc:14-bookworm bash -euo pipefail -c '
cp -r /lp /tmp/lp
python3 -I /kit/reestimate.py --lemur-plus /tmp/lp --out-dir /out \
  /port/lemur_multihop_n10000.json:eps15 /port/lemur_multihop_eps40.json:eps40 \
  /port/lemur_multihop_eps64.json:eps64 | tee /out/feasibility.tsv
cd /tmp/lp/labrador/lemur_plus
if [ "$NATIVE_AVX512" = 1 ]; then
  make lemur_plus_shape >/out/build.log 2>&1
else
  make lemur_plus_shape CFLAGS="-std=c2x -D_GNU_SOURCE -w -fwrapv -O3 -march=haswell -maes -mpclmul -I.. -I/simde -I/kit/avx512_compat -include lab_avx512_compat.h" >/out/build.log 2>&1
fi
gcc -march=native -Q --help=target 2>/dev/null | grep -E "^ +-march=" >>/out/build.log
{ uname -m; grep -m1 "model name" /proc/cpuinfo; nproc; gcc --version | head -1; } >/out/machine.txt
printf "label\trep\tproof_KiB\tprove_s\tverify_s\tstatus\n" >/out/bench_raw.tsv
while IFS=$'"'"'\t'"'"' read -r label expected args; do
  for rep in $(seq 1 "$REPS"); do
    if log=$(./lemur_plus_shape $args </dev/null 2>&1); then st=ok; else st="FAILED($?)"; fi
    kib=$(sed -n "s/.*Chihuahua Pack size:[[:space:]]*\([0-9.]*\)[[:space:]]*KB.*/\1/p" <<<"$log" | tail -1)
    pt=$(sed -n "s/.*Chihuahua Pack proving time:[[:space:]]*\([0-9.]*\)s.*/\1/p" <<<"$log" | tail -1)
    vt=$(sed -n "s/.*Chihuahua Pack verification time:[[:space:]]*\([0-9.]*\)s.*/\1/p" <<<"$log" | tail -1)
    printf "%s\t%s\t%s\t%s\t%s\t%s\n" "$label" "$rep" "${kib:--}" "${pt:--}" "${vt:--}" "$st" >>/out/bench_raw.tsv
    if [ "$rep" = 1 ] || [ "$st" != ok ]; then printf "%s\n" "$log" >"/out/log-$label-rep$rep.txt"; fi
  done
done </out/candidates.tsv
python3 -I - <<"PY"
import csv, statistics as st
rows = list(csv.DictReader(open("/out/bench_raw.tsv"), delimiter="\t"))
exp = {l.split("\t")[0]: l.split("\t")[1] for l in open("/out/candidates.tsv")}
with open("/out/results.tsv", "w") as fh:
    fh.write("label\texpected_KiB\tproof_KiB\tprove_s_median\tverify_s_median\treps\tcheck\n")
    for lab in dict.fromkeys(r["label"] for r in rows):
        rs = [r for r in rows if r["label"] == lab and r["status"] == "ok"]
        if not rs:
            fh.write(f"{lab}\t{exp[lab]}\tFAILED\t-\t-\t0\t-\n"); continue
        sizes = sorted({r["proof_KiB"] for r in rs})
        size = sizes[0] if len(sizes) == 1 else "/".join(sizes)
        pt = st.median(float(r["prove_s"]) for r in rs)
        vt = st.median(float(r["verify_s"]) for r in rs)
        chk = "-"
        if exp[lab] != "-":
            chk = "ok" if len(sizes) == 1 and abs(float(sizes[0]) - float(exp[lab])) < 0.05 else "MISMATCH"
        fh.write(f"{lab}\t{exp[lab]}\t{size}\t{pt:.4f}\t{vt:.4f}\t{len(rs)}\t{chk}\n")
PY
cat /out/results.tsv
'
