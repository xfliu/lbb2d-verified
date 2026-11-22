#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r2
export OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --kappa0 15943/25000 --nref 3 --procs 32 --log v2_sq_n3_063772.log --dump dump_v2_sq_n3.npz > v2_sq_n3_063772.out 2>&1 &
$PY lbb_polygon_certify.py --data rect_r002.npz --kappa0 1401/2000,701/1000 --nref 1 --procs 12 --log v2_rect.log --dump dump_v2_rect.npz > v2_rect.out 2>&1 &
wait
echo JOB_DONE >> v2a.status
