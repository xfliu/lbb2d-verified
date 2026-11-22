#!/bin/bash
# usage: runcert3.sh name deg L M nlist [ng]
name=$1; deg=$2; L=$3; M=$4; nl=$5; ng=${6:-16}
mkdir -p cert3
if [ ! -f cert3/trial_$name.json ]; then LBB_THREADS=4 OMP_NUM_THREADS=4 ./env/bin/python lbb2d_certify_lower.py trial --domain square_hole --deg $deg --L $L --M $M --n $nl --ng $ng --out cert3/trial_$name.json > cert3/trial_$name.log 2>&1; fi
if [ ! -f cert3/cert_$name.json ]; then ./env/bin/python lbb2d_certify_lower.py certify --trial cert3/trial_$name.json --out cert3/cert_$name.json > cert3/cert_$name.log 2>&1; fi
