#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r4
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sqf_n128.npz --weight matrix --kappa0 6367/10000,63671/100000,15918/25000,63673/100000 --nref 1 --procs 4 --log cert_mw_sqf128_n1.log --dump dump_mw_sqf128_n1.npz > cert_mw_sqf128_n1.out 2>&1

echo JOB_DONE >> c8.status
