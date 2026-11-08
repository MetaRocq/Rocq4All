import SparseMatcherProbe

/- Generate ordinary case analysis with Lean 4.34.0, and check in Lean that the
   exported classifier agrees with the sparse version on every constructor.
   Export only ActionProbe.isInternalExpanded; its dependency closure does not
   need the sparse helper or the equality theorem. -/
set_option backward.match.sparseCases false

def ActionProbe.isInternalExpanded : ActionProbe → Bool
  | assign _ | condThen _ | condElse _ => true
  | _ => false

theorem ActionProbe.isInternalExpanded_eq (a : ActionProbe) :
    a.isInternalExpanded = a.isInternal := by
  cases a <;> rfl
