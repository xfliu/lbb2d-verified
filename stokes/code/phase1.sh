#!/bin/bash
export PATH=$HOME/.juliaup/bin:$PATH
export OPENBLAS_NUM_THREADS=8
cd $SERVER_A_ROOT/lbbapp/stokes
VP=$HOME/Workspace/Julia_LIB/Lib/VFEM.jl
mkdir -p p1 && cd p1
for dom in lshape hole; do for s in 8 16; do
  /usr/bin/time -v julia --project=$VP -t 4 ../vfem_lambda1.jl $dom $s > lam_${dom}_${s}.log 2>&1
done; done
/usr/bin/time -v julia --project=$VP -t 16 ../run_case.jl square 4,8,16,32,64 3 1,4 > sq.log 2>&1
/usr/bin/time -v julia --project=$VP -t 16 ../run_case.jl lshape 4,8,16,32,64 3 1,4 > ls.log 2>&1
echo PHASE1_DONE > done.txt
