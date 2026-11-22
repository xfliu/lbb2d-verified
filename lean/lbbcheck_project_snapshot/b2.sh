#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 8-15 lake build Lbbcheck.Checker Lbbcheck.Poly3 ) > logs/b2_build.log 2>&1; echo "EXIT $?" >> logs/b2_build.log
echo B2_DONE >> logs/b2.status
