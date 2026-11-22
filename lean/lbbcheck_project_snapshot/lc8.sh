#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 0-15 lake build Lbbcheck.TrialCubeD08 ) > logs/lc8_build.log 2>&1; echo "EXIT $?" >> logs/lc8_build.log; ( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 0-15 lake build Lbbcheck.TrialCubeD16 ) > logs/lc16_build.log 2>&1; echo "EXIT $?" >> logs/lc16_build.log
echo LC8_DONE >> logs/lc8.status
