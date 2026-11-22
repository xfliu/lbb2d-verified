#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
taskset -c 0-1 sh -c 'gzip -6 -c run_lsh_n2/lbbx_lsh_n2_k1019_1250.txt > run_lsh_n2/lbbx_lsh_n2_k1019_1250.txt.gz; gzip -6 -c data/prop_lsh_n2_k1019_1250.txt > run_lsh_n2/prop_lsh_n2_k1019_1250.txt.gz'; sha256sum run_lsh_n2/*.gz > run_lsh_n2/gz.sha256
echo GZLSH_DONE >> logs/gzlsh.status
