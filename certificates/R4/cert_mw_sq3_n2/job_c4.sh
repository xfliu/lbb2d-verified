#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r4
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq3_r02.npz --weight matrix --kappa0 6377/10000,319/500 --nref 2 --procs 4 --log cert_mw_sq3_n2.log --dump dump_mw_sq3_n2.npz > cert_mw_sq3_n2.out 2>&1

echo JOB_DONE >> c4.status
