#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r3
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data cz5.npz --kappa0 149/200,3/4 --nref 1 --procs 8 --log cert_cz5_n1.log --dump dump_cz5_n1.npz > cert_cz5_n1.out 2>&1

echo JOB_DONE >> jZ5.status
