-- Lean 4.34.0; open equations exercise a cycle between two nested auxiliaries.
inductive NestedRose (A : Type) : Type where
 | leaf : A → NestedRose A
 | node : List (NestedRose A) → NestedRose A
inductive NestedGarden : Type where
 | wrap : NestedRose NestedGarden → NestedGarden
noncomputable def foldGarden : NestedGarden → Bool :=
 NestedGarden.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
 (motive_3 := fun _ => Bool) (fun _ x => x) (fun _ x => !x)
 (fun _ x => x) false (fun _ _ h t => xor h t)
noncomputable def foldRose : NestedRose NestedGarden → Bool :=
 NestedGarden.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
 (motive_3 := fun _ => Bool) (fun _ x => x) (fun _ x => !x)
 (fun _ x => x) false (fun _ _ h t => xor h t)
noncomputable def foldRoses : List (NestedRose NestedGarden) → Bool :=
 NestedGarden.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
 (motive_3 := fun _ => Bool) (fun _ x => x) (fun _ x => !x)
 (fun _ x => x) false (fun _ _ h t => xor h t)
theorem roseNodeEquation (xs : List (NestedRose NestedGarden)) :
 foldRose (.node xs) = foldRoses xs := rfl
theorem roseConsEquation (h : NestedRose NestedGarden) (t : List (NestedRose NestedGarden)) :
 foldRoses (h :: t) = xor (foldRose h) (foldRoses t) := rfl
