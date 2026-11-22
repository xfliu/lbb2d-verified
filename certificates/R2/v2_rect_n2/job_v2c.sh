#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r2
export OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
export OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --kappa0 63771/100000 --nref 3 --procs 20 --log v2_sq_n3_063771.log > v2_sq_n3_063771.out 2>&1 &
$PY lbb_polygon_certify.py --data rect_r002.npz --kappa0 7008/10000 --nref 2 --procs 10 --log v2_rect_n2.log --dump dump_v2_rect_n2.npz > v2_rect_n2.out 2>&1 &
$PY lbb_polygon_check_gram.py --data sq_r08_p16.npz --dump dump_v2_sq_n3.npz --depth 10 > check_gram_v2_sq_n3.log 2>&1 &
wait

echo JOB_DONE >> v2c.status
