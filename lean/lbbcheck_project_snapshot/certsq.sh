#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -v taskset -c 8-15 lake env lean -j 12 --load-dynlib=.lake/build/lib/liblbbcheck_LbbExec.so Lbbcheck/CertSqf64.lean ) > logs/CertSqf64.log 2>&1; echo "EXIT $?" >> logs/CertSqf64.log
( /usr/bin/time -v taskset -c 8-15 lake env lean -j 12 --load-dynlib=.lake/build/lib/liblbbcheck_LbbExec.so Lbbcheck/CertSqf256.lean ) > logs/CertSqf256.log 2>&1; echo "EXIT $?" >> logs/CertSqf256.log
echo CERTSQ_DONE >> logs/certsq.status
