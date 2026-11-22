#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
cd run && OPENBLAS_NUM_THREADS=1 /usr/bin/time -f 'WALL %e s MAXRSS %M KB' $SERVER_A_ROOT/lbbcert/env/bin/python ../scripts/ref_check.py lbbx_sqf64_n1_k15919_25000.txt > ../logs/ref64.log 2>&1; cd ..
echo REF64_DONE >> logs/ref64.status
