#!/bin/bash
# run_validation.sh -- re-run the cheap parts of the supplement on a server and compare with the stored results.
# Usage (from the supplement root):   PY=/path/to/python  [JULIA=julia VFEM=/path/to/VFEM.jl]  bash validation/run_validation.sh
# PY must have numpy, scipy, python-flint 0.9.0 (see verifier/environment/).  Outputs go to validation/out/.
set -u
cd "$(dirname "$0")/.."
PY=${PY:-python3}; OUT=validation/out; mkdir -p $OUT/rebuild $OUT/trial $OUT/verifier $OUT/stokes
echo "START $(date -Is)" > $OUT/STATUS
# 1. integrity of every file of the supplement
sha256sum -c --quiet SHA256SUMS > $OUT/sha256_check.txt 2>&1; echo "sha256sum -c exit $?" >> $OUT/sha256_check.txt
# 2. paper numbers <-> files, and the decimal roundings of all 53 certified statements
$PY validation/check_manifest.py > $OUT/check_manifest.txt 2>&1; echo "exit $?" >> $OUT/check_manifest.txt
$PY validation/check_rounding.py > $OUT/check_rounding.txt 2>&1; echo "exit $?" >> $OUT/check_rounding.txt
# 3. verifier reruns (two short certificates; same procs / thread settings as the original runs)
( cd $OUT/verifier && export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
  /usr/bin/time -v $PY ../../../verifier/lbb_polygon_certify.py --data ../../../data/sqf_n64.npz --weight matrix --kappa0 15919/25000 --nref 1 --procs 4 --log rerun_sqf64_n1.log > rerun_sqf64_n1.out 2> rerun_sqf64_n1.time; echo "exit $?" >> rerun_sqf64_n1.out ) &
P1=$!
( cd $OUT/verifier && export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
  /usr/bin/time -v $PY ../../../verifier/lbb_polygon_certify.py --data ../../../data/sq3_r02.npz --weight matrix --kappa0 319/500 --nref 1 --procs 4 --log rerun_sq3_n1.log > rerun_sq3_n1.out 2> rerun_sq3_n1.time; echo "exit $?" >> rerun_sq3_n1.out ) &
P2=$!
# 4. trial bounds: re-run the Arb certification of every trial function used in the paper
while read t; do b=$(basename $t .json)
  /usr/bin/time -v $PY trial/lbb2d_certify_lower.py certify --trial ${t/\/cert_/\/trial_} --out $OUT/trial/$b.json > $OUT/trial/$b.log 2> $OUT/trial/$b.time; echo "exit $?" >> $OUT/trial/$b.log
done < validation/trial_jobs.txt
# 5. data files: rebuild with the packaged builder and compare sha256
while read mode f builder opts; do
  o=$OUT/rebuild/${mode}_$f
  ( cd verifier && PYTHONPATH=. $PY ../$builder $opts --out ../$o > ../$o.log 2>&1 ); echo "exit $?" >> $o.log
done < validation/rebuild_jobs.txt
wait $P1; wait $P2
# 6. Stokes (optional, needs julia + VFEM.jl): small meshes only
if [ -n "${VFEM:-}" ]; then
  ( cd $OUT/stokes && ${JULIA:-julia} --project=$VFEM -t 4 ../../../stokes/code/run_case.jl square 4,8,16 3 1,4 > square.log 2>&1; echo "exit $?" >> square.log
    ${JULIA:-julia} --project=$VFEM -t 4 ../../../stokes/code/vfem_lambda1.jl lshape 8 > lam_lshape_8.log 2>&1; echo "exit $?" >> lam_lshape_8.log )
fi
$PY validation/compare_reruns.py > $OUT/SUMMARY.txt 2>&1
echo "DONE $(date -Is)" >> $OUT/STATUS
