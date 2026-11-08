/- Reproduce the sparse-case conversion slowdown independently of CSLib.
   Exported with Lean 4.34.0 and lean4export 3.1.0. See bench_sparse_cases.py.
   The small source generates a helper whose proof arguments compute a closed
   Nat.hasNotBit test; this does not exercise the large-natural import limit. -/
inductive ActionProbe where
  | assign (n : Nat)
  | sendValue (p n : Nat)
  | recvValue (p n : Nat)
  | sendLabel (p n : Nat)
  | recvLabel (p n : Nat)
  | condThen (n : Nat)
  | condElse (n : Nat)

def ActionProbe.isInternal : ActionProbe → Bool
  | assign _ | condThen _ | condElse _ => true
  | _ => false
