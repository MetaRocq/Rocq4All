#!/bin/bash
# run3.sh LABEL N : nnrat, html, dblL concurrently (3 processes) for wrapper ldN
O=/tmp/claude-1004/r188/bin/one.sh; X=/tmp/claude-1004/r188/ld3/ld$2.checker.exe
rm -f /tmp/claude-1004/r188/out/v/$1.{nnrat,html,dblL}.{prog,res,err}
SECS=200 $O $X $1 /home/rocq4lean/cslib-storage/slices/nnrat.ndjson --ln &
SECS=150 $O $X $1 /dev/shm/r178-out/sl/html.ndjson --ln &
SECS=200 $O $X $1 /home/rocq4lean/cslib-storage/slices/dblL.ndjson --ln &
wait
python3 /tmp/claude-1004/r188/ld3/slow.py $1
for b in nnrat html dblL; do grep -a "^LD3" /tmp/claude-1004/r188/out/v/$1.$b.err | cut -c1-900; done
