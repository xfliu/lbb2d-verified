#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
mkdir -p run_lsh_n2 && cd run_lsh_n2
cp -n $SERVER_A_ROOT/lbbcert/r4/lsh_r002.npz .
sha256sum lsh_r002.npz ../verifier/lbb_polygon_certify.py > sha_inputs.txt
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2
/usr/bin/time -v taskset -c 0-7 $SERVER_A_ROOT/lbbcert/env/bin/python ../verifier/lbb_polygon_certify.py --data lsh_r002.npz --weight matrix --kappa0 1019/1250 --nref 2 --procs 4 --log cert_lsh_n2_export.log --export lbbx_lsh_n2 > cert_lsh_n2_export.out 2>&1
echo "EXIT $?" >> cert_lsh_n2_export.out
cd ..
echo EXPLSH_DONE >> logs/explsh.status
