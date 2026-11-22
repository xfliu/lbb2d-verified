#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r3
export OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sqh_b.npz --kappa0 24/25,481/500 --nref 1 --procs 16 --log cert_sqh_b_n1.log --dump dump_sqh_b_n1.npz > cert_sqh_b_n1.out 2>&1

echo JOB_DONE >> hc1.status
