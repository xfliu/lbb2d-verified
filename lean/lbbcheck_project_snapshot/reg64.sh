#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
mkdir -p runreg64 && cd runreg64
cp -n ../run/sqf_n64.npz .
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
/usr/bin/time -v taskset -c 0-7 $SERVER_A_ROOT/lbbcert/env/bin/python ../verifier/lbb_polygon_certify.py --data sqf_n64.npz --weight matrix --kappa0 15919/25000 --nref 1 --procs 4 --log reg.log --export lbbx_reg > reg.out 2>&1
echo "EXIT $?" >> reg.out; cd ..
echo REG64_DONE >> logs/reg64.status
