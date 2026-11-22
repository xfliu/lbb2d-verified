export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbfull
( /usr/bin/time -v taskset -c 0-7 nice -n 10 lake build LbbFull.Sqf64Mesh 2>&1 | grep -v '^trace' | grep -v 'Note:\|Hint:\|linter' | tail -40 ) 2>&1 | grep 'error\|✔\|✖\|Elapsed\|Maximum\|depends\|Build'
echo __DONE__
