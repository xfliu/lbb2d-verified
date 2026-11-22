export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbreliab
rm -f Smoke.lean Probe.lean smoke.sh smoke.out nobuild.log smoke.log b?.sh b?.out b10.sh b10.out dbg1.sh dbg1.out
rm -rf .lake/build
{ echo "== lbbreliab clean build $(date -Iseconds) on $(lean --version 2>/dev/null) =="; echo "toolchain: $(cat lean-toolchain)"; ( time nice -n 10 lake build -v ) 2>&1 | grep -v '^trace: .*LEAN_PATH' ; echo "BUILD_EXIT ${PIPESTATUS[0]}"; } > build.log 2>&1
{ echo "== lake env lean AxiomsCheck.lean =="; ( time nice -n 10 lake env lean AxiomsCheck.lean ) 2>&1; echo "AXIOMS_EXIT $?"; } > axioms.log 2>&1
grep -rn 'sorry\|admit\|^axiom\|sorryAx' LbbReliab LbbReliab.lean AxiomsCheck.lean > sorry_grep.txt; echo "grep exit $? (1 = no matches)" >> sorry_grep.txt
cd .. && tar czf lbbreliab/lbbreliab_src.tgz --exclude='lbbreliab/.lake' --exclude='lbbreliab/*.tgz' --exclude='lbbreliab/*.out' --exclude='lbbreliab/*.sh' lbbreliab && cd lbbreliab
tar tzf lbbreliab_src.tgz > tar_list.txt
echo MATHPROOFS_CHANGED $(find ../mathproofs -newer .setup_marker | wc -l) > integrity.txt

echo __DONE__
