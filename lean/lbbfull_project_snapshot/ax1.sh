#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbfull
export PATH=$HOME/.elan/bin:$PATH
( ( taskset -c 0-7 nice -n 10 lake env lean AxiomsCheck.lean 2>&1 ; echo AX_EXIT $? ) > axioms.log 2>&1 ) > ax1.out 2>&1
echo __DONE__ >> ax1.out
