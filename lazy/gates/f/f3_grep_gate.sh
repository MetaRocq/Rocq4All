#!/bin/sh
# F3 grep gate (F-PLAN §2): the driver block's 14 rows are reached only through their
# _0/_S equations (ValueDriverBlock: vrows/vrows_in, X_S), never by unfolding.
#   sh lazy/gates/f/f3_grep_gate.sh            (exit 0 iff no violation in the F3 files)
# Checked on comment-stripped text of each file:
#   (1) cbn/simpl/cbv/lazy/hnf with a positive list [...] naming a row,
#   (2) unfold/Transparent/delta of a row,
#   (3) any mention of the seal's internals (DrFuel, dr_fuel, dr_body, dr_unf, drbody).
# Sealing modules (excluded): ValueDriverBlock.v, ValueDriverTree.v.  VGReduct.v (W3) and
# ValueDirectModel.v (W4) are reported (REPORT lines) but do not fail the gate.
cd "$(dirname "$0")/../../theories" || exit 3
F3="ValueDriverSound.v ValueDriverSoundA.v ValueDriverSoundB.v ValueDriverSoundC.v ValueDriverSoundD.v
ValueDriverSoundE.v ValueDriverSoundF.v ValueDriverSoundQ.v ValueDriverComplete.v ValueDriverCompleteA.v
ValueDriverCompleteA2.v ValueDriverCompleteB.v ValueDriverCompleteC.v ValueDriverCompleteC2.v
ValueDriverCompleteC3.v ValueDriverVerdict.v ValueDriverNos.v ValueDriver.v Red1aK.v ValueDirectEntries.v
ValueTreeEntriesTypes.v ValueTreeEntriesNos.v"
LATER="VGReduct.v ValueDirectModel.v"
python3 -I - "$F3" "$LATER" <<'PY'
import re, sys
rows = "vreduce vquot vqnode vsingleton vcompare vtypes vtelescope veqappr veqwhnf vrigid vneutral vblock vframes vargs".split()
R = r"\b(?:%s)\b" % "|".join(rows)
def strip(s):
    out, d, i = [], 0, 0
    while i < len(s):
        if s.startswith("(*", i): d += 1; i += 2; continue
        if d and s.startswith("*)", i): d -= 1; i += 2; continue
        if d == 0 or s[i] == "\n": out.append(s[i])
        i += 1
    return "".join(out)
pats = [
  ("reduction list", re.compile(r"\b(?:cbn|simpl|cbv|lazy|hnf|compute)\s*\[[^\]]*" + R)),
  ("unfold", re.compile(r"\b(?:unfold|Transparent|Strategy[^.]*)\s+[^.;|]*?" + R)),
  ("seal internals", re.compile(r"\b(?:DrFuel|dr_fuel|dr_body|dr_unf|drbody)\b")),
]
def scan(files):
    hits = []
    for f in files.split():
        try: s = strip(open(f).read())
        except FileNotFoundError: print("note: missing", f); continue
        for n, line in enumerate(s.split("\n"), 1):
            for name, p in pats:
                if p.search(line): hits.append("%s:%d: [%s] %s" % (f, n, name, line.strip()))
    return hits
bad = scan(sys.argv[1]); later = scan(sys.argv[2])
for h in later: print("REPORT (deferred file):", h)
for h in bad: print("FAIL:", h)
print("ok: no row unfolding in the %d F3 files" % len(sys.argv[1].split()) if not bad else "FAIL: %d site(s)" % len(bad))
sys.exit(1 if bad else 0)
PY
