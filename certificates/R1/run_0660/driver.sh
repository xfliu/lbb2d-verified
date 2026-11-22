#!/bin/bash
cd $SERVER_A_ROOT/lbbcert
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4
PY=$SERVER_A_ROOT/lbbcert/env/bin/python
run() { tag=$1; shift; /usr/bin/time -v $PY lbb_square_certify.py --data lbb_square_cert_data.npz --procs 8 --log runs/run_$tag.log "$@" > runs/run_$tag.out 2>&1; echo "exit $?" >> runs/run_$tag.out; }
echo "WAVE1 $(date)" > runs/driver.status
run 0660 --kappa0 33/50 --save-x runs/X_0660.npz --dump runs/dump_0660.npz & p1=$!
run 06575 --kappa0 263/400 --dump runs/dump_06575.npz & p2=$!
run 0657 --kappa0 657/1000 --dump runs/dump_0657.npz & p3=$!
run 0640 --kappa0 16/25 & p4=$!
wait $p1; wait $p2; wait $p3; wait $p4
echo "WAVE2 $(date)" >> runs/driver.status
run 06565 --kappa0 1313/2000 --dump runs/dump_06565.npz & p1=$!
run 0656 --kappa0 82/125 & p2=$!
run 0660_corrupt_flip --kappa0 33/50 --load-x runs/X_0660.npz --corrupt 0:-1 & p3=$!
run 0660_corrupt_34 --kappa0 33/50 --load-x runs/X_0660.npz --corrupt 0:3/4 & p4=$!
wait $p1; wait $p2; wait $p3; wait $p4
echo "WAVE3 $(date)" >> runs/driver.status
for t in 0660 06575 0657 06565; do
  if [ -f runs/dump_$t.npz ]; then
    $PY lbb_square_check_gram.py --data lbb_square_cert_data.npz --dump runs/dump_$t.npz --depth 8 > runs/check_gram_$t.log 2>&1 &
    $PY lbb_square_check_trial.py --data lbb_square_cert_data.npz --dump runs/dump_$t.npz > runs/check_trial_$t.log 2>&1 &
  fi
done
wait
echo "ALL_DONE $(date)" >> runs/driver.status
