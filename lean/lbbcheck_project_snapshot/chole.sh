#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -v taskset -c 8-15 lake env lean -j 12 --load-dynlib=.lake/build/lib/liblbbcheck_LbbExec.so Lbbcheck/CertHole.lean ) > logs/CertHole.log 2>&1; echo "EXIT $?" >> logs/CertHole.log
echo CHOLE_DONE >> logs/chole.status
