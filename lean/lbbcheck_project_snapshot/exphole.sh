#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
mkdir -p run_sqh3_n2 && cd run_sqh3_n2
cp -n $SERVER_A_ROOT/lbbcert/r4/sqh3_r08.npz .
sha256sum sqh3_r08.npz ../verifier/lbb_polygon_certify.py > sha_inputs.txt
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
/usr/bin/time -v taskset -c 16-23 $SERVER_A_ROOT/lbbcert/env/bin/python ../verifier/lbb_polygon_certify.py --data sqh3_r08.npz --weight matrix --kappa0 4761/5000 --nref 2 --procs 4 --log cert_sqh3_n2_export.log --export lbbx_sqh3_n2 > cert_sqh3_n2_export.out 2>&1
echo "EXIT $?" >> cert_sqh3_n2_export.out
cd ..
echo EXPHOLE_DONE >> logs/exphole.status
