#!/bin/bash
export MAMBA_ROOT_PREFIX=$SERVER_B_ROOT/lbbrect/mamba
$SERVER_B_ROOT/lbbrect/bin/micromamba create -y -p $SERVER_B_ROOT/lbbrect/env -c conda-forge python=3.11 numpy=2.4.6 scipy=1.17.1 python-flint=0.9.0 cvxpy clarabel mpmath > $SERVER_B_ROOT/lbbrect/mkenv.log 2>&1
echo EXIT $? >> $SERVER_B_ROOT/lbbrect/mkenv.log
