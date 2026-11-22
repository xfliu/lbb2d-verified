#!/bin/bash
export PATH=$HOME/.juliaup/bin:$PATH
export OPENBLAS_NUM_THREADS=16
cd $SERVER_A_ROOT/lbbapp/stokes
VP=$HOME/Workspace/Julia_LIB/Lib/VFEM.jl
mkdir -p p3 && cd p3
free -g > free_before.txt
/usr/bin/time -v julia --project=$VP -t 16 ../run_case.jl cube 8 3 1,4 > cube3_s8.log 2>&1
/usr/bin/time -v julia --project=$VP -t 16 ../run_case.jl cube 12 2 1,4 > cube2_s12.log 2>&1
echo PHASE3_DONE > done.txt
