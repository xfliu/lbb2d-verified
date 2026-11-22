export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbfull
( /usr/bin/time -v taskset -c 0-7 nice -n 10 lake build LbbFull.Sqf64Inst 2>&1 | grep -v '^trace' | grep -v 'Note:\|Hint:\|linter' ) 2>&1 | grep -A14 'Sqf64\|error\|Elapsed\|Maximum res' | grep -v 'deprecated\|̵\|^$' | tail -80
echo __DONE__
