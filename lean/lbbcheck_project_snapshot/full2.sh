#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 16-23 lake build Lbbcheck ) > logs/full2_build.log 2>&1; echo "EXIT $?" >> logs/full2_build.log
echo FULL2_DONE >> logs/full2.status
