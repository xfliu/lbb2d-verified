#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 0-15 lake build Lbbcheck.TrialCubeD08 ) > logs/lc08_build.log 2>&1; echo "EXIT $?" >> logs/lc08_build.log
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 0-15 lake build Lbbcheck.TrialCubeD16 ) > logs/lc16_build.log 2>&1; echo "EXIT $?" >> logs/lc16_build.log
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 0-15 lake build Lbbcheck.TrialCubeD24 ) > logs/lc24_build.log 2>&1; echo "EXIT $?" >> logs/lc24_build.log

echo LCALL_DONE >> logs/lcall.status
