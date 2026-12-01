# Locally nameless fast checker: prototype

This is the untrusted OCaml prototype evaluated in `docs/ln-checker-design.md`, sections 12 to 12.6.
It is not part of the verified checker. It plugs into the extracted checker at one call site and
answers "yes" or "no answer". On "no answer" the reference checker runs as before. A bug in the
prototype therefore costs only speed, never soundness, as long as its "yes" answers are sound.
The design document explains how to make them provably sound.

## Files

- `r160tc.ml`: the checker. It uses locally nameless terms with hash-consing, typed free variables,
  lazy delta in the reference's evaluation order, recursor iota on unfolding, and closed same-head
  evaluation. Open fixpoints are read back to Template and passed to the reference guard. Its caches
  are reset under a node cap, with adaptive compaction.
- `bench.ml`: the single-declaration benchmark linked as `NAME.exe`.
- `patches/TemplateNatStagedContext.ml.patch`: the hook. It replaces the call to
  `direct_arithmetic_constant_check` with `R160tc.constant`, which falls back to that call.
- `patches/declaration_progress.ml.patch`: a measurement-only stall sampler. When `R160SAMPLE=S` is
  set and no progress event has been written for S seconds, it prints the OCaml call stack to stderr,
  at most every `R160SAMPLEEVERY` seconds.
- `r174str.ml` and `patches/LeanStringTranslate.ml.patch`: the string literal prototype (measurement
  only). With `R174STR=1` the translator declares each Lean string literal constant with a
  `tString` payload instead of elaborating it to a character list with helper constants, and
  `r160tc.ml` checks it as a `Str` node: type String, equality on bytes, and expansion to
  `String.ofList [Char.ofNat c, ...]` only when forced (projection, match, recursive argument,
  comparison against `String.ofList`, or as a last resort). The reference checker cannot check the
  marker, so use it with `R160=ln` only. Without `R174STR` the behaviour is unchanged.
- `patches/TemplateCertifiedStrategy.ml{,i}.patch`: a measurement-only log of the shortcut driver's
  requests.
- `scripts/mk.sh NAME`: an incremental rebuild of `$LN_BUILD` that links `NAME.exe` and
  `NAME.checker.exe`.
- `scripts/b1.py` and `scripts/b2.py`: drivers for full-export runs.
  - Both take `CHECKER EXPORT LABEL [SECONDS]`, apply an RLIMIT_AS of `B1AS_GB` GB, and write
    `B1.LABEL.{progress,stdout,stderr,result.json}` into `$B1OUT`.
  - `b2.py` also stops after `B1STALL` seconds without a progress event and records `/proc` state.
- `scripts/sub.py`: cuts a dependency-closed export slice that ends at a given declaration.
- `scripts/nextdecl.py`: lists the declarations that follow a given name in an export.
- `scripts/pre.sh`: feeds an export to a checker through a pipe.

## Rebuilding

1. Build the pipeline (`pipeline/_build`).
2. Copy its `.ml`/`.mli` files into a fresh `$LN_BUILD`, then copy `r160tc.ml` there too.
3. Apply the hook patch with `patch -p1` in `$LN_BUILD`. The other patches are optional.
4. Copy `bench.ml` to the parent of `$LN_BUILD`, then run `LN_TEMPLATE=<checkout>/template scripts/mk.sh NAME`.

## Environment

- `R160`:
  - `ln`: the fast checker, with reference fallback on "no answer".
  - `both`: run both and report DISAGREE.
  - `off`: reference only.
- `R160FBSECS`, `R160FBVMKB`: time and memory caps for the reference fallback. Hitting either
  records ASSUMED or ASSUMED-OOM, which means not checked; measurement only.
- `R160LOG`: a per-constant TSV with these columns: seq, name, fast verdict, fast seconds, nodes,
  reference verdict, reference seconds, translation seconds, environment-load seconds.
- `R160MEM=N`: a memory line every N declarations.
- `R160COMPACTF`: the compaction factor.
- `R160GDBG`: print guard failures.
- `R160NATBIG` (default 4096): a Nat operation whose second operand evaluates to a literal at
  least this big while the first does not stays neutral (no unfolding); 0 disables this.
- `R160SPEC` (default 20000): step budget for the speculative same-head argument comparison in
  lazy delta; on exhaustion the comparison answers no and both sides are unfolded. 0 disables it.
- `R160NATOPEN=0`: evaluate Nat operations only on closed operands (the t28 gate).
- `R160SUCCLAZY=0`: fold `Nat.succ` by evaluating its argument (the pre-t27 behaviour).
- `R160FAILDBG`: print the first 60 failed conversion pairs.
- `R160ONLY=s1,s2,...`: check only constants whose name contains one of the substrings and trust
  the others. Unsound, for measurement only.
