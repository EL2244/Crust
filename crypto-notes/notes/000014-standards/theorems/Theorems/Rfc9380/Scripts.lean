import Theorems.Rfc9380.Field

/-! Appendix H: the recommended `Z` is the first candidate that meets the criteria of section 6. -/
namespace Standards.Rfc9380
variable {F : Type} [Field F]

/-- `Z` is the first of `ctr, -ctr, ctr + 1, -(ctr + 1), …` with the property `C`. -/
def IsFirst (C : F → Prop) (ctr Z : F) : Prop :=
  ∃ n : ℕ, (∀ i < n, ¬C (ctr + i) ∧ ¬C (-(ctr + i))) ∧ C Z ∧ (Z = ctr + n ∨ ¬C (ctr + n) ∧ Z = -(ctr + n))

end Standards.Rfc9380
