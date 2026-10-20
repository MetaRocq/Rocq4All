#!/bin/sh
# Tests of the extracted pipeline (run by `make test`).
#   1. export_tests.exe prints the quoted test environments to tests/*.r4a;
#   2. checker.exe runs on each; an accepted file is run again on its own
#      output, which must be byte-identical (the output is a fixpoint);
#   3. negative tests: the ill-typed environments are rejected, a truncated
#      and a garbled file are parse errors.
# Time and peak memory come from /usr/bin/time when it is available.
cd "$(dirname "$0")" || exit 3
mkdir -p tests/out
./export_tests.exe tests > /dev/null || exit 3
if [ -x /usr/bin/time ]; then TIME="/usr/bin/time -f %es,%MKB -o tests/out/time"; else TIME=; fi
failures=0

run() { # run NAME INPUT OUTPUT: prints the verdict, time and memory
  verdict=$($TIME ./checker.exe "$2" "$3")
  usage=$(tail -n 1 tests/out/time 2>/dev/null)
  printf '%-26s %-12s %s\n' "$1" "$verdict" "$usage"
}

expect() { # expect NAME VERDICT INPUT
  out=tests/out/$1.out.r4a
  result=$(run "$1" "$3" "$out")
  echo "$result"
  case "$result" in
    *" $2 "*) ;;
    *) echo "  FAIL: expected $2"; failures=$((failures + 1)); return ;;
  esac
  if [ "$2" = ACCEPT ]; then
    run "$1 (on output)" "$out" "$out.2" | sed 's/^/  /'
    if cmp -s "$out" "$out.2"; then echo "  fixpoint: output identical"
    else echo "  FAIL: output is not a fixpoint"; failures=$((failures + 1)); fi
  fi
}

for f in tests/*.r4a; do
  name=$(basename "$f" .r4a)
  case "$name" in
    bad_*) expect "$name" REJECT "$f" ;;
    # Outside what the checker accepts, with the same verdict on the quoted
    # environment.  The first rejected declarations: the mutual block even,
    # Vector.t, and (le_trans), prod (universes, stdlib), inverted.
    mutual|vector|le_trans|universes|inverted|stdlib) expect "$name" REJECT "$f" ;;
    *) expect "$name" ACCEPT "$f" ;;
  esac
done

head -c 300 tests/nat.r4a > tests/out/truncated.r4a
expect truncated "PARSE ERROR" tests/out/truncated.r4a
printf 'R4A 1\nnot an environment\n' > tests/out/garbled.r4a
expect garbled "PARSE ERROR" tests/out/garbled.r4a

echo "failures: $failures"
[ "$failures" -eq 0 ]
