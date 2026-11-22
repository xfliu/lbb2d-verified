#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
cd run_rect_n2 && OPENBLAS_NUM_THREADS=4 /usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 10-15 $SERVER_A_ROOT/lbbcert/env/bin/python ../scripts/prep_proposal.py lbbx_rect_n2_k3501_5000.txt ../data/prop_rect_n2_k3501_5000.txt > ../logs/preprect.log 2>&1; ln -sf ../run_rect_n2/lbbx_rect_n2_k3501_5000.txt ../data/lbbx_rect_n2_k3501_5000.txt; cd ..
echo PREPRECT_DONE >> logs/preprect.status
