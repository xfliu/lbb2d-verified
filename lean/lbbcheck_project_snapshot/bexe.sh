#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( time taskset -c 8-15 lake build LbbExec lbbbench ) > logs/bexe.log 2>&1
echo BEXE_DONE >> logs/bexe.status
