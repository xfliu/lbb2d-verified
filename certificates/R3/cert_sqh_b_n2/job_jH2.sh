#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r3
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
while ! grep -q '\[E2\]' cert_cz5_n2.out; do sleep 10; done
$PY lbb_polygon_certify.py --data sqh_b.npz --kappa0 961/1000 --nref 2 --procs 8 --log cert_sqh_b_n2.log --dump dump_sqh_b_n2.npz > cert_sqh_b_n2.out 2>&1

echo JOB_DONE >> jH2.status
