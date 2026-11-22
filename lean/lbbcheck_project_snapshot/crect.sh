#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -v taskset -c 10-15 lake env lean -j 12 --load-dynlib=.lake/build/lib/liblbbcheck_LbbExec.so Lbbcheck/CertRect.lean ) > logs/CertRect.log 2>&1; echo "EXIT $?" >> logs/CertRect.log
echo CRECT_DONE >> logs/crect.status
