import Init
/-! Optional Lean 4.34.0 high-code-point UTF-8 performance fixture.
    Export with lean4export StringLiteralsStress -- PrimitiveStringStress.{...}. -/
namespace PrimitiveStringStress
noncomputable def empty : String := ""
noncomputable def ascii : String := "Lean"
noncomputable def unicode : String := "λ∃∀🎉"
noncomputable def nul : String := "a\x00b"
theorem ascii_equation : ascii = String.ofList ['L', 'e', 'a', 'n'] := rfl
theorem unicode_equation : unicode = String.ofList ['λ', '∃', '∀', '🎉'] := rfl
theorem unicode_bytes : unicode.toByteArray.data.toList.map UInt8.toNat =
  [206, 187, 226, 136, 131, 226, 136, 128, 240, 159, 142, 137] := rfl
end PrimitiveStringStress
