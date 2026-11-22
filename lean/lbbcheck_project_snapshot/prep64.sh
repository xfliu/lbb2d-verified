#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
cd run && OPENBLAS_NUM_THREADS=4 /usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-11 $SERVER_A_ROOT/lbbcert/env/bin/python ../scripts/prep_proposal.py lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt > ../logs/prep64.log 2>&1; cd ..
echo PREP64_DONE >> logs/prep64.status
