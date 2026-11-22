#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 8-9 lake build Lbbcheck.TrialCubeD48 ) > logs/lc48_build.log 2>&1; echo "EXIT $?" >> logs/lc48_build.log
echo LC48_DONE >> logs/lc48.status
