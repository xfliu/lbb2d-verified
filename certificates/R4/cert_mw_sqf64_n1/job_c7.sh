#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r4
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sqf_n64.npz --weight matrix --kappa0 2547/4000,15919/25000,31839/50000,398/625 --nref 1 --procs 4 --log cert_mw_sqf64_n1.log --dump dump_mw_sqf64_n1.npz > cert_mw_sqf64_n1.out 2>&1

echo JOB_DONE >> c7.status
