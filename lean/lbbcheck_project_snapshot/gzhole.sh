#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
taskset -c 16-17 sh -c 'gzip -6 -c run_sqh3_n2/lbbx_sqh3_n2_k4761_5000.txt > run_sqh3_n2/lbbx_sqh3_n2_k4761_5000.txt.gz; gzip -6 -c data/prop_sqh3_n2_k4761_5000.txt > run_sqh3_n2/prop_sqh3_n2_k4761_5000.txt.gz'; sha256sum run_sqh3_n2/*.gz > run_sqh3_n2/gz.sha256
echo GZHOLE_DONE >> logs/gzhole.status
