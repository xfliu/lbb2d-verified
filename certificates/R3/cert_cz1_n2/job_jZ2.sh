#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r3
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data cz1.npz --kappa0 433/500,1733/2000 --nref 2 --procs 8 --log cert_cz1_n2.log --dump dump_cz1_n2.npz > cert_cz1_n2.out 2>&1

echo JOB_DONE >> jZ2.status
