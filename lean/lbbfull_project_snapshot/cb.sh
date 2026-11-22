#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbfull
export PATH=$HOME/.elan/bin:$PATH
( rm -f cb.done cb.pss; (bash pss.sh cb &) ; rm -rf .lake/build
( /usr/bin/time -v taskset -c 0-7 nice -n 10 lake build 2>&1 ; echo BUILD_EXIT $? ) > build.log 2>&1
( taskset -c 0-7 nice -n 10 lake env lean AxiomsCheck.lean 2>&1 ; echo AX_EXIT $? ) > axioms.log 2>&1
touch cb.done; sleep 3 ) > cb.out 2>&1
echo __DONE__ >> cb.out
