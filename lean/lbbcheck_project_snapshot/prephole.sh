#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
cd run_sqh3_n2 && OPENBLAS_NUM_THREADS=4 /usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 $SERVER_A_ROOT/lbbcert/env/bin/python ../scripts/prep_proposal.py lbbx_sqh3_n2_k4761_5000.txt ../data/prop_sqh3_n2_k4761_5000.txt > ../logs/prep_sqh3_n2.log 2>&1; ln -sf ../run_sqh3_n2/lbbx_sqh3_n2_k4761_5000.txt ../data/lbbx_sqh3_n2_k4761_5000.txt; cd ..
echo PREPHOLE_DONE >> logs/prephole.status
