inductive OptionalTree where
  | node (child : Option OptionalTree)

inductive ResultTree where
  | node (child : Except Nat ResultTree)

noncomputable def optionalDepth : OptionalTree → Nat :=
  @OptionalTree.rec (fun _ => Nat) (fun _ => Nat)
    (fun _ n => n+1) 0 (fun _ n => n)

noncomputable def resultDepth : ResultTree → Nat :=
  @ResultTree.rec (fun _ => Nat) (fun _ => Nat)
    (fun _ n => n+1) (fun n => n) (fun _ n => n)

theorem byNone : optionalDepth (.node none) = 1 := rfl
theorem bySome (x : OptionalTree) :
    optionalDepth (.node (some x)) = optionalDepth x + 1 := rfl
theorem byError (n : Nat) : resultDepth (.node (.error n)) = n + 1 := rfl
theorem byOk (x : ResultTree) :
    resultDepth (.node (.ok x)) = resultDepth x + 1 := rfl
