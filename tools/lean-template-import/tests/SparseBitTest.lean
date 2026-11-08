import Init.Data.Nat.Bitwise.Basic

/-- The closed Boolean constraint produced by the sparse matcher. -/
theorem sparseBitTest : (Nat.land 1 (Nat.shiftRight 97 1) == 1) = false := rfl
