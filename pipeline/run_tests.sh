#!/bin/sh
# Tests of the extracted pipeline (run by `make test`).
#   1. export_tests.exe prints the quoted test environments to tests/*.ndjson
#      (the rocq4all dialect, export/FORMAT.md) and their flags and expected
#      verdicts to tests/manifest (Inputs.v);
#   2. checker.exe runs on each with its flags (--sprop or --prop); an
#      accepted file is run again on its own output (with --rocq: an output
#      is always of the rocq4all dialect), which must be byte-identical (the
#      output is a fixpoint);
#   3. negative tests: files cut in the middle of a line (a cut at a line
#      boundary can be a valid file: one such cut is a positive test), a
#      garbled file, a meta line without format.dialect or with another
#      dialect name or version, a second meta line, a Lean declaration
#      line in a Rocq file are parse errors;
#   4. Lean exports (fixtures/lean): the two files of lean4export 3.1 are
#      accepted (and their outputs are fixpoints), Features.ndjson (with
#      partial and unsafe declarations) is rejected, and all three are
#      DECLINED under --rocq; a Rocq file is DECLINED under --lean;
#   5. --reprint prints the two lean4export files back byte for byte (the
#      string copies in export/theories/LeanTests.v must not drift from
#      them), Features.ndjson to a fixpoint, and a Rocq file identically;
#   6. the crafted Lean exports of fixtures/lean/crafted, against the
#      verdicts of their manifest (the same exit codes as upstream's OCaml
#      importer, see the manifest);
#   7. --bisect names the failing declaration, a run out of stack is
#      DECLINED, and a bad command line is a usage error (3).
#   8. optional, skipped with a message when Lean or lean4export is not
#      available: lean4export's own reader (Export/Parse.lean, compiled
#      here) reads the Lean fixtures, and, for every Rocq output of step 1,
#      its prefix before the first Rocq-only record and its shared records,
#      and fails on the full file with "Unknown export object"
#      (lean_reader.lean; the Lean-reader rule of export/FORMAT.md,
#      section 5).  R4A_LEAN4EXPORT is the lean4export checkout (default
#      $HOME/research/repro/lean4export), R4A_LEAN a lean executable
#      (default: the toolchain of its lean-toolchain under elan, else
#      `lean` on the PATH).
# Every run is wrapped in `timeout ${R4A_TIMEOUT:-300}`; a timeout is a
# failure.  Time and peak memory come from /usr/bin/time when available.
# The stack is raised: the translation of a Lean export recurses deeply
# (natVal 100000 needs more than the default 8 MB).
# R4A_ENGINE=lazy|eager runs every check with --engine=lazy|eager (WP-V7;
# empty: the default engine, old).
ulimit -s unlimited 2>/dev/null || true
cd "$(dirname "$0")" || exit 3
ENGINE_FLAG=${R4A_ENGINE:+--engine=$R4A_ENGINE}
rm -rf tests && mkdir -p tests/out
./export_tests.exe tests > /dev/null || exit 3
if [ -x /usr/bin/time ]; then TIME="/usr/bin/time -f %es,%MKB -o tests/out/time"; else TIME=; fi
LIMIT=${R4A_TIMEOUT:-300}
failures=0

fail() { echo "  FAIL: $1"; failures=$((failures + 1)); }

# The command-line flags of a word list: "sprop rocq" -> "--sprop --rocq".
flags_of() { for w in $1; do printf ' --%s' "$w"; done; }

run() { # run NAME FLAGS INPUT OUTPUT: prints the verdict, time and memory
  rm -f tests/out/time "$4"
  # shellcheck disable=SC2046
  verdict=$($TIME timeout "$LIMIT" ./checker.exe $ENGINE_FLAG $(flags_of "$2") "$3" "$4" \
    < /dev/null 2> tests/out/stderr)
  code=$?
  if [ "$code" -eq 124 ]; then verdict=TIMEOUT
  elif [ -z "$verdict" ]; then verdict="CRASH($code)"; fi
  usage=$(tail -n 1 tests/out/time 2>/dev/null)
  printf '%-26s %-10s %-12s %s\n' "$1" "$2" "$verdict" "$usage"
}

expect() { # expect NAME FLAGS VERDICT INPUT
  out=tests/out/$1.out.ndjson
  result=$(run "$1" "$2" "$4" "$out")
  echo "$result"
  case "$result" in
    *" $3 "*) ;;
    *) fail "expected $3"; return ;;
  esac
  if [ "$3" = ACCEPT ]; then
    again=$(echo $(echo "$2" | sed 's/lean//; s/rocq//') rocq) # the output is rocq4all
    run "$1 (on output)" "$again" "$out" "$out.2" | sed 's/^/  /'
    if cmp -s "$out" "$out.2"; then echo "  fixpoint: output identical"
    else fail "output is not a fixpoint"; fi
  fi
}

reprint() { # reprint NAME INPUT OUTPUT: --reprint, exit code 0
  if timeout "$LIMIT" ./checker.exe $ENGINE_FLAG --reprint "$2" "$3" > /dev/null 2>&1; then :
  else fail "$1: --reprint failed"; fi
}

identical() { # identical NAME INPUT: --reprint gives INPUT back
  reprint "$1" "$2" "tests/out/$1.reprint"
  if cmp -s "$2" "tests/out/$1.reprint"; then printf '%-26s reprint    identical\n' "$1"
  else printf '%-26s reprint    differs\n' "$1"; fail "reprint of $2 is not byte-identical"; fi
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

# Garbled lines and meta lines.  Without format.dialect the file is
# detected as a Lean export, and fails the Lean parser (or is DECLINED
# under --rocq); with a dialect of another name or version it is detected
# as rocq4all and fails the rocq4all parser.
printf '%s\nnot an environment\n' "$(head -n 1 $add)" > tests/out/garbled.ndjson
expect garbled sprop "PARSE ERROR" tests/out/garbled.ndjson
dialect='"dialect":{"name":"rocq4all","version":"1"},'
sed "1s/$dialect//" $add > tests/out/no_dialect.ndjson
expect no_dialect sprop "PARSE ERROR" tests/out/no_dialect.ndjson
expect no_dialect_rocq rocq DECLINED tests/out/no_dialect.ndjson
sed '1s/"version":"1"}/"version":"2"}/' $add > tests/out/dialect_version.ndjson
expect dialect_version sprop "PARSE ERROR" tests/out/dialect_version.ndjson
sed '1s/"rocq4all"/"lean4"/' $add > tests/out/dialect_name.ndjson
expect dialect_name sprop "PARSE ERROR" tests/out/dialect_name.ndjson
{ head -n 1 $add; cat $add; } > tests/out/two_metas.ndjson
expect two_metas sprop "PARSE ERROR" tests/out/two_metas.ndjson
printf 'not a meta line\n' > tests/out/no_meta.ndjson
expect no_meta sprop "PARSE ERROR" tests/out/no_meta.ndjson
expect no_meta_lean lean "PARSE ERROR" tests/out/no_meta.ndjson

# A Lean declaration in a Rocq file: right after the header, and at the end.
retro=$(grep -n -m 1 '^{"retro"' $add | cut -d: -f1)
lean_def='{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}'
{ head -n "$retro" $add; echo "$lean_def"; } > tests/out/lean_def_after_header.ndjson
expect lean_def_after_header sprop "PARSE ERROR" tests/out/lean_def_after_header.ndjson
{ cat $add; echo "$lean_def"; } > tests/out/lean_def_at_end.ndjson
expect lean_def_at_end sprop "PARSE ERROR" tests/out/lean_def_at_end.ndjson

# Lean exports, detected and forced; the other dialect is DECLINED.
expect lean_DirectImport sprop ACCEPT fixtures/lean/DirectImport.ndjson
expect lean_QuotImport sprop ACCEPT fixtures/lean/QuotImport.ndjson
expect lean_QuotImport_forced "sprop lean" ACCEPT fixtures/lean/QuotImport.ndjson
expect lean_Features sprop REJECT fixtures/lean/Features.ndjson
for f in fixtures/lean/*.ndjson; do
  expect "lean_$(basename "$f" .ndjson)_rocq" rocq DECLINED "$f"
done
expect add_lean lean DECLINED $add
expect add_forced "sprop rocq" ACCEPT $add

# Reprint: lean4export's own files byte for byte, Features.ndjson (keys in
# any order, whitespace, escapes) to a fixpoint, a Rocq file identically.
identical reprint_DirectImport fixtures/lean/DirectImport.ndjson
identical reprint_QuotImport fixtures/lean/QuotImport.ndjson
reprint reprint_Features fixtures/lean/Features.ndjson tests/out/Features.reprint
if cmp -s fixtures/lean/Features.ndjson tests/out/Features.reprint; then
  fail "Features.ndjson is expected to change on reprint"
fi
identical reprint_Features_2 tests/out/Features.reprint
identical reprint_add $add
reprint_out=$(timeout "$LIMIT" ./checker.exe $ENGINE_FLAG --reprint tests/out/no_meta.ndjson 2> /dev/null)
code=$?
printf '%-26s reprint    %s (%d)\n' reprint_no_meta "$reprint_out" "$code"
[ "$code" -eq 2 ] || fail "--reprint of a file that does not parse: exit $code, expected 2"

# Crafted Lean exports: the verdicts of the manifest, and their exit codes.
while read -r name code verdict; do
  case "$name" in '#'*|'') continue ;; esac
  expect "$name" sprop "$verdict" "fixtures/lean/crafted/$name.ndjson"
  timeout "$LIMIT" ./checker.exe $ENGINE_FLAG "fixtures/lean/crafted/$name.ndjson" > /dev/null 2>&1
  got=$?
  [ "$got" -eq "$code" ] || fail "$name: exit code $got, expected $code"
done < fixtures/lean/crafted/manifest

# --bisect on a checker rejection: the ill-typed constant of bad_ill_typed.
timeout "$LIMIT" ./checker.exe $ENGINE_FLAG --bisect tests/bad_ill_typed.ndjson > /dev/null 2> tests/out/bisect
bisect=$(grep 'First failing declaration' tests/out/bisect)
printf '%-26s bisect     %s\n' bad_ill_typed "$bisect"
case "$bisect" in
  *"First failing declaration #"*) ;;
  *) fail "--bisect did not name a declaration" ;;
esac

# Out of stack: natVal 100000 at a 1 MB stack is DECLINED, not a crash.
small=$( (ulimit -s 1024 && timeout "$LIMIT" ./checker.exe $ENGINE_FLAG \
  fixtures/lean/crafted/natVal_100000.ndjson 2> /dev/null); echo " ($?)")
small=$(echo $small)
printf '%-26s stack 1MB  %s\n' natVal_100000 "$small"
case "$small" in
  *"DECLINED (2)"*) ;;
  *) fail "a stack overflow must be DECLINED with exit code 2" ;;
esac

# Usage errors.
for args in "" "--fuel 10 tests/add.ndjson" "--sprop --prop tests/add.ndjson" \
            "--rocq --lean tests/add.ndjson" "a b c"; do
  # shellcheck disable=SC2086
  ./checker.exe $ENGINE_FLAG $args > /dev/null 2>&1
  code=$?
  printf '%-26s usage      exit %d\n' "\"$args\"" "$code"
  [ "$code" -eq 3 ] || fail "usage error expected (3)"
done

# Lean-reader conformance (optional).
lean_conformance() {
  l4e=${R4A_LEAN4EXPORT:-$HOME/research/repro/lean4export}
  if [ ! -f "$l4e/Export/Parse.lean" ]; then
    echo "lean reader: skipped (no lean4export at $l4e; set R4A_LEAN4EXPORT)"
    return
  fi
  lean=${R4A_LEAN:-}
  if [ -z "$lean" ] && [ -f "$l4e/lean-toolchain" ]; then
    toolchain=$(sed 's|/|--|; s|:|---|' "$l4e/lean-toolchain")
    candidate=${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/bin/lean
    [ -x "$candidate" ] && lean=$candidate
  fi
  [ -z "$lean" ] && lean=$(command -v lean)
  if [ -z "$lean" ]; then
    echo "lean reader: skipped (no lean; set R4A_LEAN)"
    return
  fi
  echo "lean reader: $("$lean" --version | head -n 1), $l4e"
  lib=$(pwd)/tests/out/lean
  mkdir -p "$lib/Export"
  if ! (cd "$l4e" && timeout "$LIMIT" "$lean" --root=. -o "$lib/Export/Parse.olean" \
          Export/Parse.lean) > tests/out/lean.log 2>&1; then
    cat tests/out/lean.log; fail "lean reader: Export/Parse.lean does not compile"; return
  fi
  reader() { LEAN_PATH=$lib timeout "$LIMIT" "$lean" --run lean_reader.lean "$@" < /dev/null; }
  for f in fixtures/lean/DirectImport.ndjson fixtures/lean/QuotImport.ndjson; do
    result=$(reader read "$f")
    printf '%-26s lean read  %s\n' "$(basename "$f" .ndjson)" "$result"
    case "$result" in PARSED*) ;; *) fail "lean reader: $f" ;; esac
  done
  # Extra inner keys of shared records (relevance, proj's ind and npars).
  { head -n 1 tests/add.ndjson
    echo '{"in":1,"str":{"pre":0,"str":"x"}}'
    echo '{"ie":0,"sort":0}'
    echo '{"bvar":0,"ie":1}'
    echo '{"forallE":{"binderInfo":"default","body":1,"name":1,"relevance":"irrelevant","type":0},"ie":2}'
    echo '{"ie":3,"lam":{"binderInfo":"default","body":1,"name":1,"relevance":"irrelevant","type":0}}'
    echo '{"ie":4,"letE":{"body":1,"name":1,"nondep":false,"relevance":"irrelevant","type":0,"value":1}}'
    echo '{"ie":5,"proj":{"idx":0,"ind":1,"npars":2,"struct":1,"typeName":1}}'
  } > tests/out/inner_keys.ndjson
  result=$(reader read tests/out/inner_keys.ndjson)
  printf '%-26s lean read  %s\n' inner_keys "$result"
  case "$result" in PARSED*) ;; *) fail "lean reader: extra inner keys" ;; esac
  while read -r name _; do
    result=$(reader conform "tests/$name.ndjson" "tests/out/$name.lean")
    printf '%-26s lean       %s\n' "$name" "$result"
    case "$result" in ok:*) ;; *) fail "lean reader: $name" ;; esac
  done < tests/manifest
}
lean_conformance

echo "failures: $failures"
[ "$failures" -eq 0 ]
