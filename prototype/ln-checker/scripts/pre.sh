#!/bin/bash
# pre.sh EXE --incremental --lean EXPORT : feeds the export through a pipe (no /tmp copy). Whole export unless R160PREFIX_MB is set.
exe=$1; shift; inp=${@: -1}
if [ -n "$R160PREFIX_MB" ]; then head -c ${R160PREFIX_MB}M "$inp" | sed '$d' | exec "$exe" --incremental --lean /dev/stdin
else exec "$exe" --incremental --lean /dev/stdin < "$inp"; fi
