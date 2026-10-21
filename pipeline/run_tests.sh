#!/bin/sh
# Tests of the extracted pipeline (run by `make test`).
#   1. export_tests.exe prints the quoted test environments to tests/*.ndjson
#      (the rocq4all dialect, export/FORMAT.md) and their flags and expected
#      verdicts to tests/manifest (Inputs.v);
#   2. checker.exe runs on each with its flags (--sprop or --prop); an
#      accepted file is run again on its own output, which must be
#      byte-identical (the output is a fixpoint);
#   3. negative tests: files cut in the middle of a line (a cut at a line
#      boundary can be a valid file: one such cut is a positive test), a
#      garbled file, a meta line without format.dialect or with another
#      dialect name or version, a second meta line, a Lean declaration
#      line in a Rocq file, and the Lean fixtures of fixtures/lean (no
#      dialect) are parse errors.
# Every run is wrapped in `timeout ${R4A_TIMEOUT:-300}`; a timeout is a
# failure.  Time and peak memory come from /usr/bin/time when available.
cd "$(dirname "$0")" || exit 3
rm -rf tests && mkdir -p tests/out
./export_tests.exe tests > /dev/null || exit 3
if [ -x /usr/bin/time ]; then TIME="/usr/bin/time -f %es,%MKB -o tests/out/time"; else TIME=; fi
LIMIT=${R4A_TIMEOUT:-300}
failures=0

run() { # run NAME FLAGS INPUT OUTPUT: prints the verdict, time and memory
  rm -f tests/out/time
  verdict=$($TIME timeout "$LIMIT" ./checker.exe "--$2" "$3" "$4" < /dev/null)
  code=$?
  if [ "$code" -eq 124 ]; then verdict=TIMEOUT
  elif [ -z "$verdict" ]; then verdict="CRASH($code)"; fi
  usage=$(tail -n 1 tests/out/time 2>/dev/null)
  printf '%-26s %-6s %-12s %s\n' "$1" "$2" "$verdict" "$usage"
}

expect() { # expect NAME FLAGS VERDICT INPUT
  out=tests/out/$1.out.ndjson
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
  expect "$name" "$flags" "$verdict" "tests/$name.ndjson"
done < tests/manifest

# Cuts.  add.ndjson has two declarations (nat, Nat.add); its first
# declaration line is the rinductive of nat.
add=tests/add.ndjson
first_decl=$(grep -n -m 1 -e '^{"rinductive"' -e '^{"rconst"' $add | cut -d: -f1)
head -n "$first_decl" $add > tests/out/cut_at_line.ndjson
expect cut_at_line sprop ACCEPT tests/out/cut_at_line.ndjson
head -c $(( $(head -n 5 $add | wc -c) + 10 )) $add > tests/out/cut_mid_line.ndjson
expect cut_mid_line sprop "PARSE ERROR" tests/out/cut_mid_line.ndjson
head -c $(( $(wc -c < $add) - 3 )) $add > tests/out/cut_last_line.ndjson
expect cut_last_line sprop "PARSE ERROR" tests/out/cut_last_line.ndjson

# Garbled lines and meta lines.
printf '%s\nnot an environment\n' "$(head -n 1 $add)" > tests/out/garbled.ndjson
expect garbled sprop "PARSE ERROR" tests/out/garbled.ndjson
dialect='"dialect":{"name":"rocq4all","version":"1"},'
sed "1s/$dialect//" $add > tests/out/no_dialect.ndjson
expect no_dialect sprop "PARSE ERROR" tests/out/no_dialect.ndjson
sed '1s/"version":"1"}/"version":"2"}/' $add > tests/out/dialect_version.ndjson
expect dialect_version sprop "PARSE ERROR" tests/out/dialect_version.ndjson
sed '1s/"rocq4all"/"lean4"/' $add > tests/out/dialect_name.ndjson
expect dialect_name sprop "PARSE ERROR" tests/out/dialect_name.ndjson
{ head -n 1 $add; cat $add; } > tests/out/two_metas.ndjson
expect two_metas sprop "PARSE ERROR" tests/out/two_metas.ndjson

# A Lean declaration in a Rocq file: right after the header, and at the end.
retro=$(grep -n -m 1 '^{"retro"' $add | cut -d: -f1)
lean_def='{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}'
{ head -n "$retro" $add; echo "$lean_def"; } > tests/out/lean_def_after_header.ndjson
expect lean_def_after_header sprop "PARSE ERROR" tests/out/lean_def_after_header.ndjson
{ cat $add; echo "$lean_def"; } > tests/out/lean_def_at_end.ndjson
expect lean_def_at_end sprop "PARSE ERROR" tests/out/lean_def_at_end.ndjson

# The Lean fixtures are another dialect (they fail at the meta line).
for f in fixtures/lean/*.ndjson; do
  expect "lean_$(basename "$f" .ndjson)" sprop "PARSE ERROR" "$f"
done

echo "failures: $failures"
[ "$failures" -eq 0 ]
