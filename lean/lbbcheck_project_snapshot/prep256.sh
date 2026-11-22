#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
cd run256 && OPENBLAS_NUM_THREADS=2 /usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 14-15 $SERVER_A_ROOT/lbbcert/env/bin/python ../scripts/prep_proposal.py lbbx_sqf256_n2_k3979_6250.txt ../data/prop_sqf256_n2_k3979_6250.txt > ../logs/prep256.log 2>&1; cd ..
echo PREP256_DONE >> logs/prep256.status
