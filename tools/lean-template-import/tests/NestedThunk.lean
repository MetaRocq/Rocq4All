inductive DelayedTree where
  | leaf
  | delay (child : Thunk DelayedTree)

noncomputable def delayedDepth : DelayedTree → Nat :=
  @DelayedTree.rec (fun _ => Nat) (fun _ => Nat) 0
    (fun _ n => n + 1) (fun _ ih => ih ())

theorem byLeaf : delayedDepth .leaf = 0 := rfl
theorem byDelay (f : Unit → DelayedTree) :
    delayedDepth (.delay ⟨f⟩) = delayedDepth (f ()) + 1 := rfl
