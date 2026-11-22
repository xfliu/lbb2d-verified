export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbfull
( taskset -c 0-7 nice -n 10 lake build LbbFull.Sqf64Inst 2>&1 | grep -v '^trace' | grep -v 'Note:\|Hint:\|linter' | tail -80 ) 2>&1 | grep -v deprecated
echo __DONE__
