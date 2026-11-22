#!/bin/bash
cd ~/App/lbbrect/work; PY=~/App/lbbrect/env/bin/python
set -- $1
if [ "$1" = trial ]; then
  t=p1/trial_$2_$3_deg$4_m$5
  /usr/bin/time -v $PY lbb2d_certify_lower.py trial --domain $2 --deg $4 --M $5 --n $6 --out $t.json > $t.log 2>&1 && \
  /usr/bin/time -v $PY lbb2d_certify_lower.py certify --trial $t.json --out p1/cert_$2_$3_deg$4_m$5.json > p1/cert_$2_$3_deg$4_m$5.log 2>&1
  echo "TASKDONE $* $?" >> p1/done.txt
else
  /usr/bin/time -v $PY lbb_polygon_build_data.py --domain $2 --nsec $4 --rmin 0.2 --nfree 3 --npass 4 --hc_rel 0.3 --theta_max 0.4 --p 12 --out p1/$3.npz > p1/build_$3.log 2>&1
  echo "TASKDONE $* $?" >> p1/done.txt
fi
