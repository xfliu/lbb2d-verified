#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r2
export OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --kappa0 2551/4000 --nref 3 --procs 32 --log cert_sq_n3.log --dump dump_sq_n3.npz > cert_sq_n3.out 2>&1 &
$PY lbb_polygon_certify.py --data sq_r08_p16.npz --scan 31887/50000,63773/100000,15943/25000,63771/100000 --nref 3 --procs 8 --log scan_sq_n3b.log > scan_sq_n3b.out 2>&1 &
wait
echo JOB_DONE >> cert_sq3.status
