#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r3
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data cz1.npz --kappa0 217/250,869/1000 --nref 1 --procs 12 --log cert_cz1_n1.log --dump dump_cz1_n1.npz > cert_cz1_n1.out 2>&1

echo JOB_DONE >> jB.status
