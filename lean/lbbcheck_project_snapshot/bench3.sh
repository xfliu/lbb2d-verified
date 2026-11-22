#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
taskset -c 8-15 lake build LbbExec lbbbench > logs/bexe.log 2>&1
cd run
/usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 ../.lake/build/bin/lbbbench lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt 0 8 2>&1 | head -c 3000 >> ../logs/bench3.log
/usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 ../.lake/build/bin/lbbbench lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt 1 8 2>&1 | head -c 3000 >> ../logs/bench3.log
/usr/bin/time -f 'WALL %e s MAXRSS %M KB' taskset -c 8-15 ../.lake/build/bin/lbbbench lbbx_sqf64_n1_k15919_25000.txt prop_sqf64.txt 0 1 2>&1 | head -c 3000 >> ../logs/bench3.log
cd ..
echo BENCH3_DONE >> logs/bench3.status
