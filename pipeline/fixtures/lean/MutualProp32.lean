prelude
inductive PUnit : Sort u where
  | unit

namespace MutualProp32

mutual
  inductive Left (α : Type) : α → Prop where
    | base (x : α) : Left α x
    | step (x : α) (h : Right α x) : Left α x

  inductive Right (α : Type) : α → Prop where
    | step (x : α) (f : ∀ y, Left α y) (h : Left α x) : Right α x
end

theorem recover (α : Type) (x : α) (h : Right α x) : Left α x :=
  Right.rec (motive_1 := fun y _ => Left α y) (motive_2 := fun y _ => Left α y)
    Left.base (fun _ _ ih => ih) (fun _ _ _ _ ih => ih) h

end MutualProp32
