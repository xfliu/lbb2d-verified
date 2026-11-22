export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbreliab
rm -f Probe2.lean Probe3.lean Axioms1.lean Axioms2.lean p2.* p3.* a1.* a2.* d1.* d2.* t1.* t2.* t3.* t4.* i1.* i2.* i3.* g1.* s1.* 
rm -rf .lake/build
{ echo "== lbbreliab clean build (phase 2) $(date -Iseconds) =="; echo "toolchain: $(cat lean-toolchain)"; ( time nice -n 10 lake build -v ) 2>&1 | grep -v '^trace: .*LEAN_PATH' ; echo "BUILD_EXIT ${PIPESTATUS[0]}"; } > build.log 2>&1
{ echo "== lake env lean AxiomsCheck.lean =="; ( time nice -n 10 lake env lean AxiomsCheck.lean ) 2>&1; echo "AXIOMS_EXIT $?"; } > axioms.log 2>&1
grep -rn 'sorry\|admit\|^axiom\|sorryAx' LbbReliab LbbReliab.lean AxiomsCheck.lean > sorry_grep.txt; echo "grep exit $? (1 = no matches)" >> sorry_grep.txt
cd .. && tar czf lbbreliab/lbbreliab_src.tgz --exclude='lbbreliab/.lake' --exclude='lbbreliab/*.tgz' --exclude='lbbreliab/*.out' --exclude='lbbreliab/*.sh' lbbreliab && cd lbbreliab
echo MATHPROOFS_CHANGED $(find ../mathproofs -newer .setup_marker | wc -l) > integrity.txt

echo __DONE__
