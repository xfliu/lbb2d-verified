#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -v taskset -c 0-15 lake build Lbbcheck.CertSqf256 ) > logs/cert256_build.log 2>&1; echo "EXIT $?" >> logs/cert256_build.log
echo CERT256_DONE >> logs/cert256.status
