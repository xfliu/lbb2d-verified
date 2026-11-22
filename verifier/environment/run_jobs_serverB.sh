#!/bin/bash
# usage: run_jobs.sh <jobfile> <parallel>   jobfile lines:  name<TAB>command
cd ~/App/lbbrect/work
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
J=$1; P=$2; D=$(dirname $J)
cat > $D/_one.sh <<'EOF'
#!/bin/bash
cd ~/App/lbbrect/work
name=$(echo "$1" | cut -f1); cmd=$(echo "$1" | cut -f2-)
echo "START $name $(date +%s)" >> $2/done.txt
/usr/bin/time -v bash -c "$cmd" > $2/$name.out 2> $2/$name.time
echo "END $name $? $(date +%s)" >> $2/done.txt
EOF
chmod +x $D/_one.sh
tr '\n' '\0' < $J | xargs -0 -P $P -I{} $D/_one.sh "{}" $D
echo ALLDONE >> $D/done.txt

