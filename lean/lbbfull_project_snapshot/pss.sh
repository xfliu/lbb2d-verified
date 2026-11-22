#!/bin/bash
# sum of proportional set sizes (Pss) of this user's lean/lake processes; abort build above LIMIT kB
LIMIT=23068672
MAX=0
while [ ! -f "$1.done" ]; do
  S=0
  for p in $(pgrep -u $(id -u) -f 'lean|lake'); do
    v=$(awk '/^Pss:/{print $2}' /proc/$p/smaps_rollup 2>/dev/null); S=$((S + ${v:-0}))
  done
  [ $S -gt $MAX ] && MAX=$S && echo "$(date +%T) pss_sum_kB=$MAX" >> "$1.pss"
  if [ $S -gt $LIMIT ]; then echo "ABORT pss $S" >> "$1.pss"; pkill -u $(id -u) -f 'lake build'; fi
  sleep 2
done
echo "FINAL_MAX_PSS_kB=$MAX" >> "$1.pss"
