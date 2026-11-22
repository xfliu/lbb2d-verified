#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
cd run
/usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 ../.lake/build/bin/lbbbench lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt 0 8 >> ../logs/bench2.log 2>&1
/usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 ../.lake/build/bin/lbbbench lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt 1 8 >> ../logs/bench2.log 2>&1
/usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 ../.lake/build/bin/lbbbench lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt 0 1 >> ../logs/bench2.log 2>&1
cd ..
echo BENCH2_DONE >> logs/bench2.status
