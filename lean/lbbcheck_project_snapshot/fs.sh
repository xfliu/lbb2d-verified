#!/bin/bash
cd $SERVER_A_ROOT/lean-projects/lbbcheck
export PATH=$HOME/.elan/bin:$PATH
( /usr/bin/time -f 'WALL %e s  MAXRSS %M KB' lake build Lbbcheck.FinalStep ) > logs/fs_build.log 2>&1; echo "EXIT $?" >> logs/fs_build.log
echo FS_DONE >> logs/fs.status
