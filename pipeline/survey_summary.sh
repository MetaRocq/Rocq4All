#!/bin/sh
# Summary of a survey TSV (checker.exe --survey), streamed:
#   survey_summary.sh OUT.tsv [TIMEOUT_SECS]
# Counts by phase x verdict, by phase x literal kinds x verdict, the top 25
# reasons, and the declarations within a factor 2 of the timeout (ok with
# ms >= TIMEOUT/2, or timeout): their verdict is wall-clock noise, so a diff
# against another run should look at them separately.  With the natlit
# columns ops/caps ($8, $9), also the Nat literal op/cap hit totals.
export LC_ALL=C
tsv=$1; t=${2:-30}
awk -F'\t' -v half=$((t * 500)) '
NR == 1 { next }
{ pv[$3 "\t" $4]++; plv[$3 "\t" $7 "\t" $4]++; r[$3 "\t" $4 "\t" $5]++
  if (($4 == "ok" && $6 >= half) || $4 == "timeout") near[$3 "\t" $4]++
  if (NF >= 9) { ops += $8; caps += $9; if ($8 > 0) opl++; if ($9 > 0) capl++; natlit = 1 } }
END {
  print "phase\tverdict\tcount"; for (k in pv) print k "\t" pv[k] | "sort"; close("sort")
  print "\nphase\tlits\tverdict\tcount"; for (k in plv) print k "\t" plv[k] | "sort"; close("sort")
  print "\nnear the timeout (ok with ms >= " half ", or timeout):\nphase\tverdict\tcount"
  for (k in near) print k "\t" near[k] | "sort"; close("sort")
  if (natlit) printf "\nnatlit: op_hits %d on %d line(s), cap_hits %d on %d line(s)\n", ops, opl, caps, capl
  print "\ntop reasons (count phase verdict reason):"
  for (k in r) if (k !~ /\tok\t$/) print r[k] "\t" k | "sort -t\"\t\" -k1,1nr -k2 | head -25"; close("sort -t\"\t\" -k1,1nr -k2 | head -25")
}' "$tsv"
