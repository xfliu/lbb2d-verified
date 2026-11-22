export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbfull
{ echo "== lbbfull build $(date -Iseconds) =="; ( /usr/bin/time -v taskset -c 0-7 nice -n 10 lake build -v ) 2>&1 | grep -v '^trace: .*LEAN_PATH' ; echo "BUILD_EXIT ${PIPESTATUS[0]}"; } > build.log 2>&1
{ echo "== lake env lean AxiomsCheck.lean =="; ( taskset -c 0-7 nice -n 10 lake env lean AxiomsCheck.lean ) 2>&1; echo "AXIOMS_EXIT $?"; } > axioms.log 2>&1
echo __DONE__
