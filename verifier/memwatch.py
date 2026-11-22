#!/usr/bin/env python
"""memwatch.py -- run a command and record wall time and peak memory of its whole process tree
(sum of proportional set sizes from /proc/<pid>/smaps_rollup, sampled every 3 s).  Bookkeeping only.
Usage: python memwatch.py <report file> <command ...>"""
import sys, os, time, subprocess
def descendants(root):
    kids = {}
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                with open('/proc/%s/stat' % d) as f: s = f.read()
                ppid = int(s[s.rindex(')')+2:].split()[1]); kids.setdefault(ppid, []).append(int(d))
            except Exception: pass
    out = [root]; i = 0
    while i < len(out): out += kids.get(out[i], []); i += 1
    return out
def pss_kb(pid):
    try:
        with open('/proc/%d/smaps_rollup' % pid) as f:
            for line in f:
                if line.startswith('Pss:'): return int(line.split()[1])
    except Exception: return 0
    return 0
t0 = time.time(); p = subprocess.Popen(sys.argv[2:]); peak = 0
while p.poll() is None:
    peak = max(peak, sum(pss_kb(q) for q in descendants(p.pid))); time.sleep(3)
with open(sys.argv[1], 'w') as f:
    f.write('command: %s\nexit code: %d\nwall time: %.0f s\npeak memory: %.2f GB (sum of proportional set sizes of the process tree, sampled every 3 s)\n'
            % (' '.join(sys.argv[2:]), p.returncode, time.time()-t0, peak/1048576.0))
sys.exit(p.returncode)
