#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r4
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data rect_r002.npz --weight matrix --kappa0 3501/5000,1751/2500 --nref 1 --procs 6 --log cert_mw_rect_n1.log --dump dump_mw_rect_n1.npz > cert_mw_rect_n1.out 2>&1

echo JOB_DONE >> c1.status
