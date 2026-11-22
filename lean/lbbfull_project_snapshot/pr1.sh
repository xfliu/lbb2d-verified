export PATH=$HOME/.elan/bin:$PATH
cd $SERVER_A_ROOT/lean-projects/lbbfull
timeout 300 lake env lean scratch/Probe.lean 2>&1 | head -80
echo __DONE__
