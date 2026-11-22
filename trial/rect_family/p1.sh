#!/bin/bash
cd ~/App/lbbrect/work
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
PY=~/App/lbbrect/env/bin/python
mkdir -p p1
RS="rect_r1_1 rect_r7_8 rect_r3_4 rect_r5_8 rect_r9_16 rect_r1_2 rect_r3_8 rect_r1_4"
: > p1/tasks.txt
for d in $RS; do
 echo "trial $d A 32 20 1,2,3,4,6,8,10,12,14,16,18" >> p1/tasks.txt
 echo "trial $d B 24 80 1,2,3,4,6,8,12,16,24,32,40,48,56,64,72" >> p1/tasks.txt
 echo "trial $d C 40 40 1,2,3,4,6,8,12,16,20,24,28,32,36" >> p1/tasks.txt
 echo "trial $d D 48 20 1,2,3,4,6,8,10,12,14,16,18" >> p1/tasks.txt
done
echo "build square sqf_n256_regr 256" >> p1/tasks.txt
echo "build square sqf_n512 512" >> p1/tasks.txt
for d in rect_r7_8 rect_r3_4 rect_r5_8 rect_r9_16 rect_r1_2 rect_r3_8 rect_r1_4; do echo "build $d ${d}_n64 64" >> p1/tasks.txt; done
cat > p1/one.sh <<'EOF'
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
EOF
chmod +x p1/one.sh
# builds first (longest), then trials
(grep '^build' p1/tasks.txt; grep '^trial' p1/tasks.txt) | xargs -P 24 -I{} p1/one.sh "{}"
echo ALLDONE >> p1/done.txt

