#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r4
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --weight matrix --kappa0 319/500,639/1000 --nref 1 --procs 4 --log cert_mw_sq_n1.log --dump dump_mw_sq_n1.npz > cert_mw_sq_n1.out 2>&1

echo JOB_DONE >> c14.status
