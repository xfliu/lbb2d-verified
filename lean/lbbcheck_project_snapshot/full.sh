#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 0-15 lake build Lbbcheck ) > logs/full_build.log 2>&1; echo "EXIT $?" >> logs/full_build.log
echo FULL_DONE >> logs/full.status
