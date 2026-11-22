#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -v taskset -c 0-15 lake build Lbbcheck.CertSqf64 ) > logs/cert64_build.log 2>&1; echo "EXIT $?" >> logs/cert64_build.log
echo CERT64_DONE >> logs/cert64.status
