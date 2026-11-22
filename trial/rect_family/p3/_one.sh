#!/bin/bash
cd ~/App/lbbrect/work
name=$(echo "$1" | cut -f1); cmd=$(echo "$1" | cut -f2-)
echo "START $name $(date +%s)" >> $2/done.txt
/usr/bin/time -v bash -c "$cmd" > $2/$name.out 2> $2/$name.time
echo "END $name $? $(date +%s)" >> $2/done.txt
