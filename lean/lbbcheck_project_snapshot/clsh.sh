#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -v taskset -c 4-23 lake env lean -j 12 --load-dynlib=.lake/build/lib/liblbbcheck_LbbExec.so Lbbcheck/CertLsh.lean ) > logs/CertLsh.log 2>&1; echo "EXIT $?" >> logs/CertLsh.log
echo CLSH_DONE >> logs/clsh.status
