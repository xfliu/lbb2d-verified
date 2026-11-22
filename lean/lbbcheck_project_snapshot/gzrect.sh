#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
taskset -c 8 sh -c 'gzip -6 -c run_rect_n2/lbbx_rect_n2_k3501_5000.txt > run_rect_n2/lbbx_rect_n2_k3501_5000.txt.gz; gzip -6 -c data/prop_rect_n2_k3501_5000.txt > run_rect_n2/prop_rect_n2_k3501_5000.txt.gz'; sha256sum run_rect_n2/*.gz > run_rect_n2/gz.sha256
echo GZRECT_DONE >> logs/gzrect.status
