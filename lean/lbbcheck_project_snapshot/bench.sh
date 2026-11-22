#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
lake build Lbbcheck.Exec > logs/bench.log 2>&1; ( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' lake env lean bench/Bench.lean ) >> logs/bench.log 2>&1; echo "EXIT $?" >> logs/bench.log
echo BENCH_DONE >> logs/bench.status
