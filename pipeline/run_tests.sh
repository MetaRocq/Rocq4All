#!/bin/sh
# Tests of the extracted pipeline (run by `make test`).
#   1. export_tests.exe prints the quoted test environments to tests/*.r4a
#      and their flags and expected verdicts to tests/manifest (Inputs.v);
#   2. checker.exe runs on each with its flags (--sprop or --prop); an
#      accepted file is run again on its own output, which must be
#      byte-identical (the output is a fixpoint);
#   3. negative tests: a truncated and a garbled file are parse errors.
# Time and peak memory come from /usr/bin/time when it is available.
cd "$(dirname "$0")" || exit 3
rm -rf tests && mkdir -p tests/out
./export_tests.exe tests > /dev/null || exit 3
if [ -x /usr/bin/time ]; then TIME="/usr/bin/time -f %es,%MKB -o tests/out/time"; else TIME=; fi
failures=0

run() { # run NAME FLAGS INPUT OUTPUT: prints the verdict, time and memory
  verdict=$($TIME ./checker.exe "--$2" "$3" "$4" < /dev/null)
  usage=$(tail -n 1 tests/out/time 2>/dev/null)
  printf '%-26s %-6s %-12s %s\n' "$1" "$2" "$verdict" "$usage"
}

expect() { # expect NAME FLAGS VERDICT INPUT
  out=tests/out/$1.out.r4a
  result=$(run "$1" "$2" "$4" "$out")
  echo "$result"
  case "$result" in
    *" $3 "*) ;;
    *) echo "  FAIL: expected $3"; failures=$((failures + 1)); return ;;
  esac
  if [ "$3" = ACCEPT ]; then
    run "$1 (on output)" "$2" "$out" "$out.2" | sed 's/^/  /'
    if cmp -s "$out" "$out.2"; then echo "  fixpoint: output identical"
    else echo "  FAIL: output is not a fixpoint"; failures=$((failures + 1)); fi
  fi
}

while read -r name flags verdict; do
  expect "$name" "$flags" "$verdict" "tests/$name.r4a"
done < tests/manifest

head -c 300 tests/nat.r4a > tests/out/truncated.r4a
expect truncated sprop "PARSE ERROR" tests/out/truncated.r4a
printf 'R4A 1\nnot an environment\n' > tests/out/garbled.r4a
expect garbled sprop "PARSE ERROR" tests/out/garbled.r4a

echo "failures: $failures"
[ "$failures" -eq 0 ]
