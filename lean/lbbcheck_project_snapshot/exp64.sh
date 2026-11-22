#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH

mkdir -p run && cd run
cp -n $SERVER_A_ROOT/lbbcert/r4/sqf_n64.npz . 
sha256sum sqf_n64.npz ../verifier/lbb_polygon_certify.py > sha_inputs.txt
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
/usr/bin/time -v $PY ../verifier/lbb_polygon_certify.py --data sqf_n64.npz --weight matrix --kappa0 15919/25000 --nref 1 --procs 4 --log cert_mw_sqf64_n1_export.log --export lbbx_sqf64_n1 > cert_mw_sqf64_n1_export.out 2>&1
echo "EXIT $?" >> cert_mw_sqf64_n1_export.out
cd ..

echo EXP64_DONE >> logs/exp64.status
