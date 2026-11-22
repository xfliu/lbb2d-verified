#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r2
export OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --kappa0 641/1000 --nref 1 --procs 14 --log v2_sq_n1.log --dump dump_v2_sq_n1.npz > v2_sq_n1.out 2>&1 &
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --kappa0 319/500 --nref 2 --procs 14 --log v2_sq_n2.log --dump dump_v2_sq_n2.npz > v2_sq_n2.out 2>&1 &
$PY lbb_polygon_certify.py --data lsh_r002.npz --kappa0 4077/5000 --nref 1 --procs 14 --log v2_lsh.log --dump dump_v2_lsh.npz > v2_lsh.out 2>&1 &
OPENBLAS_NUM_THREADS=2 $PY lbb_polygon_check_gram.py --data sq_r08_p16.npz --dump dump_sq_n2.npz --depth 10 > check_gram_sq_n2.log 2>&1 &
OPENBLAS_NUM_THREADS=2 $PY lbb_polygon_check_gram.py --data lsh_r002.npz --dump dump_lsh.npz --depth 10 > check_gram_lsh.log 2>&1 &
OPENBLAS_NUM_THREADS=2 $PY lbb_polygon_check_gram.py --data sq_r08_p16.npz --dump dump_sq_n3.npz --depth 9 > check_gram_sq_n3.log 2>&1 &
OPENBLAS_NUM_THREADS=2 $PY lbb_polygon_check_gram.py --data rect_r002.npz --dump dump_v2_rect.npz --depth 11 > check_gram_v2_rect.log 2>&1 &
wait
echo JOB_DONE >> v2b.status
