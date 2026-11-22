#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbfull
export PATH=$HOME/.elan/bin:$PATH
( ( /usr/bin/time -v taskset -c 0-7 nice -n 10 lake build LbbFull.Sqf256Cover 2>&1 | grep -v '^trace' | grep -v 'Note:\|Hint:\|linter\|deprecated\|̵'  | tail -300 ) 2>&1 | grep -v 'Page\|Swap\|Socket\|Signal\|File sys\|context\|Average\|Exit\|Minor\|Major\|Percent\|User time\|System time\|Command' ) > c256a.out 2>&1
echo __DONE__ >> c256a.out
