#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' taskset -c 8-9 lake env lean --load-dynlib=.lake/build/lib/liblbbcheck_Poly3Exec.so bench/TestD48.lean ) > logs/t48.log 2>&1
echo T48_DONE >> logs/t48.status
