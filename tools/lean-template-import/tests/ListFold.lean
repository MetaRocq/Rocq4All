inductive Rose where
  | leaf
  | node (xs : List Rose)

noncomputable def sizeTree : Rose → Nat :=
  Rose.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    1 (fun _ n => n+1) 0 (fun _ _ m n => m+n)

noncomputable def sizeList : List Rose → Nat :=
  @Rose.rec_1 (fun _ => Nat) (fun _ => Nat) 1 (fun _ n => n+1) 0 (fun _ _ m n => m+n)

theorem byLeaf : sizeTree .leaf = 1 := rfl
theorem byNode (xs : List Rose) : sizeTree (.node xs) = sizeList xs + 1 := rfl
theorem byNil : sizeList [] = 0 := rfl
theorem byCons (x : Rose) (xs : List Rose) :
    sizeList (x :: xs) = sizeTree x + sizeList xs := rfl

theorem allRose (x : Rose) : True :=
  Rose.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True)
    True.intro (fun _ p => p) True.intro (fun _ _ a _ => a) x
