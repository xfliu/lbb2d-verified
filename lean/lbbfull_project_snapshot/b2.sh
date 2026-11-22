export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbfull
( taskset -c 0-7 nice -n 10 lake build 2>&1 | grep -v '^trace' | grep -v 'warning\|Note:\|Hint:\|linter\|haveI\|The goal\|The difference\|But this' | tail -40 ); echo BUILD_EXIT ${PIPESTATUS[0]}
{ echo "== lake env lean AxiomsCheck.lean =="; ( taskset -c 0-7 nice -n 10 lake env lean AxiomsCheck.lean ) 2>&1; echo "AXIOMS_EXIT $?"; } > axioms.log 2>&1
cat axioms.log | head -40
echo __DONE__
