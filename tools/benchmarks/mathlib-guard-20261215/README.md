# Mathlib replay with the optimized native checker

For the December Lean snapshot, see the [certified Mathlib replay and
same-input prefix comparison](../mathlib-certified-20261216/).

The [native build](../../../prototype/fast-checker/README.md#optimized-native-replay)
at `5a9d7fcd1` accepted the full Mathlib Lean export with the mixed guard in
`enforce` mode. The tested tree was rebased over two set-model commits.
All files outside `setmodel` were identical before and after the rebase.

The reference is the experimental GRH driver with the strict structural
guard, rerun on the same host and input. Both replays used one worker
pinned to CPU 11, `OCAMLRUNPARAM=o=120`, `R160NATBIG=256`, and per-declaration
and constant logs. Timings exclude compilation, export and hashing.

| Build | Parsing | Setup + translation | Checking | Wall | Peak RSS |
|---|---:|---:|---:|---:|---:|
| GRH strict | 00h03min39s | 00h18min52s | 00h38min31s | 01h01min03s | 30.53 GiB |
| Port, mixed enforce | 00h02min49s | 00h22min35s | 00h36min36s | 01h02min01s | 34.58 GiB |

Each row is a single run. Wall time increased by 58 seconds and peak RSS
by 4.05 GiB. Parsing and checking were faster in the port. Setup and
translation took 223 additional seconds. Phase times are rounded independently.

## Audit

Both runs translated 731,671 source records and accepted 763,613 declarations.
The audit checked the ordered declaration names and successful progress
events against the reference. All 756,322 constant names, routes and outcomes
matched. All used the fast worker. The checked index reported zero fallbacks.

Both guards reported 10,884 direct checks, 7 constructor cases and 139 list
callbacks. The mixed guard reported zero rejected, pending or unsupported
calls. The slowest check in the port was
`CategoryTheory.Functor.OplaxMonoidal.ofBifunctor._proof_4` at 59.290 seconds.

Agreement here concerns the logged outcomes. The compact parser, native
translation changes and native worker lack an end-to-end proof. The mixed
guard still needs general semantic certificates for extended acceptances.

## SHA-256 digests

| Artifact | Digest |
|---|---|
| Mathlib export | `abd8102532783ffa0401346884de311982188f24f9460f40c27f55c114d3664c` |
| GRH strict executable | `273a151cab7849b788111fc7ad8021bacebd41637a49c8b08620dc27223f23b8` |
| Port executable | `c777972837e561d89f9ccf9ba052d001c0dc8605a4e36ebab87b4b53523e72d0` |
