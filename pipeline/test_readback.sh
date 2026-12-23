#!/usr/bin/env bash
# Exercise the CLI, including output and error handling.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
./export_tests.exe "$work" >/dev/null

expect() {
  local code=$1 word=$2 actual status=0
  shift 2
  actual=$(./checker.exe --readback "$@") || status=$?
  if [[ $code != "$status" || $word != "$actual" ]]; then
    printf 'expected %s (%s), got %s (%s) for %s\n' "$word" "$code" "$actual" "$status" "$*" >&2
    exit 1
  fi
}
roundtrip() {
  expect 0 ACCEPT "$@" "$work/first"
  expect 0 ACCEPT --rocq "$work/first" "$work/second"
  cmp "$work/first" "$work/second"
}
roundtrip --sprop --rocq "$work/add.ndjson"
roundtrip --lean fixtures/lean/QuotProp32.ndjson
expect 0 ACCEPT "$work/fix_shape.ndjson"
expect 0 ACCEPT "$work/native_fix_zero.ndjson"
expect 0 ACCEPT "$work/native_fix_succ.ndjson"
expect 0 ACCEPT --prop "$work/nat_prop.ndjson"
expect 0 ACCEPT "$work/nat_prop.ndjson" --prop
expect 2 DECLINED --lean "$work/add.ndjson"
expect 2 DECLINED --rocq fixtures/lean/QuotProp32.ndjson
printf 'invalid\n' > "$work/invalid"
expect 2 'PARSE ERROR' "$work/invalid"

# Replace the predecessor with the original argument under the successor
# binder. The type stays the same, but the recursive call no longer descends.
sed 's/"bvar":0,"ie":19/"bvar":2,"ie":19/' "$work/add.ndjson" > "$work/loop"
if cmp -s "$work/add.ndjson" "$work/loop"; then
  echo "could not locate the recursive argument in the addition fixture" >&2
  exit 1
fi
expect 1 REJECT "$work/loop" "$work/rejected"
test ! -e "$work/rejected"
echo 'Readback CLI tests passed'
