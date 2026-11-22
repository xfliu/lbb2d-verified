#!/bin/bash
export PATH=$HOME/.juliaup/bin:$PATH
export OPENBLAS_NUM_THREADS=8
cd $SERVER_A_ROOT/lbbapp/stokes
VP=$HOME/Workspace/Julia_LIB/Lib/VFEM.jl
mkdir -p p2 && cd p2
( /usr/bin/time -v julia --project=$VP -t 8 ../run_case.jl square 4,8,16,32,64,128 3 1,4 > square.log 2>&1
  /usr/bin/time -v julia --project=$VP -t 8 ../run_case.jl rect 4,8,16,32,64,128 3 1,4 > rect.log 2>&1 ) &
PA=$!
( /usr/bin/time -v julia --project=$VP -t 8 ../run_case.jl lshape 4,8,16,32,64,128 3 1,4 9.549224957 > lshape.log 2>&1
  /usr/bin/time -v julia --project=$VP -t 8 ../run_case.jl hole 4,8,16,32,64,128 3 1,4 34.74317756 > hole.log 2>&1 ) &
PB=$!
( /usr/bin/time -v julia --project=$VP -t 8 ../run_case.jl cube 1,2,4,8 2 1,4 > cube2.log 2>&1
  /usr/bin/time -v julia --project=$VP -t 8 ../vfem_lambda1.jl lshape 32 > lam_lshape_32.log 2>&1
  /usr/bin/time -v julia --project=$VP -t 8 ../vfem_lambda1.jl hole 32 > lam_hole_32.log 2>&1
  /usr/bin/time -v julia --project=$VP -t 8 ../run_case.jl cube 1,2,4 3 1,4 > cube3.log 2>&1 ) &
PC=$!
wait $PA; wait $PB; wait $PC
echo PHASE2_DONE > done.txt
