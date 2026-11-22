#!/bin/bash
cd $SERVER_A_ROOT/lbbcert/r4
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
$PY lbb_polygon_certify.py --data sq3_r02.npz --weight matrix --kappa0 6377/10000,319/500 --nref 1 --procs 4 --log cert_mw_sq3_n1.log --dump dump_mw_sq3_n1.npz > cert_mw_sq3_n1.out 2>&1
$PY lbb_polygon_certify.py --data rect_r002.npz --kappa0 701/1000 --nref 1 --procs 4 --log regr_sc_rect_n1.log > regr_sc_rect_n1.out 2>&1
$PY lbb_polygon_certify.py --data sq3_r02.npz --weight matrix --kappa0 319/500 --nref 1 --procs 4 --corrupt 0:3/4 --log cert_mw_sq3_n1_corrupt34.log > cert_mw_sq3_n1_corrupt34.out 2>&1
$PY lbb_polygon_certify.py --data sq3_r02.npz --weight matrix --kappa0 319/500 --nref 1 --procs 4 --corrupt 0:-1 --log cert_mw_sq3_n1_corruptflip.log > cert_mw_sq3_n1_corruptflip.out 2>&1
$PY lbb_polygon_certify.py --data sq3_r02.npz --weight matrix --mw-debug scalar --kappa0 13/20 --nref 1 --procs 4 --log dbg_mw_sq3_n1.log > dbg_mw_sq3_n1.out 2>&1
$PY lbb_polygon_certify.py --data sq3_r02.npz --kappa0 13/20 --nref 1 --procs 4 --log dbg_sc_sq3_n1.log > dbg_sc_sq3_n1.out 2>&1

echo JOB_DONE >> c2.status
