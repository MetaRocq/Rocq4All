# Vendored rocq-partial

Upstream: https://github.com/TheoWinterhalter/rocq-partial (MIT, see
`LICENSE`), commit `202b03696ae5b602af1c74cac6f2f73e9c8ad3dc` (2026-10-16,
"More tests"; the opam package `rocq-partial.0.1`).

`theories/` holds the library files `Util.v`, `Monad.v`, `Partial.v`,
`PFix.v`, `Effects.v`, unmodified; upstream's `Examples.v`, `src/` (the
extraction test driver) and build files are not copied.  The logical path
is `Partial`, as upstream's, bound by `configure.sh` for every subproject
that imports it, so the installed opam package is not used (and need not
be installed).  Local changes, if any, are listed below.

## Local changes

None.
