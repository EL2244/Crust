import Mathlib
/-! One gate over B says y = x⁻¹ in the byte field E (0⁻¹ = 0). -/
namespace LoggedLedger.ApprovalProof
theorem inv_iff {E : Type} [Field E] [Fintype E] (hE : Fintype.card E = 256) (x y : E) :
    (x * y ^ 128 = x ^ 128 ∧ x * y ^ 2 = y) ↔ y = x⁻¹ := by
  have p : ∀ z : E, z ≠ 0 → z ^ 255 = 1 := fun z hz => by simpa [hE] using FiniteField.pow_card_sub_one_eq_one z hz
  constructor
  · rintro ⟨a, b⟩
    by_cases hx : x = 0
    · subst hx; simpa using b.symm
    have hy : y ≠ 0 := fun h => by subst h; exact hx (by simpa using a.symm)
    exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hy (by linear_combination b))
  · rintro rfl
    by_cases hx : x = 0
    · subst hx; simp
    refine ⟨?_, by field_simp⟩
    have := p x hx
    field_simp
    linear_combination -this
theorem formZ {E B : Type} [Field E] [Fintype E] [Field B] [Algebra E B] (hE : Fintype.card E = 256) {w : B}
    (hw : w ∉ Set.range (algebraMap E B)) (x y : E) :
    algebraMap E B x * (algebraMap E B (y ^ 128) + w * algebraMap E B (y ^ 2)) =
      algebraMap E B (x ^ 128) + w * algebraMap E B y ↔ y = x⁻¹ := by
  rw [← inv_iff hE]
  constructor
  · intro h
    have e : algebraMap E B (x * y ^ 128 - x ^ 128) + w * algebraMap E B (x * y ^ 2 - y) = 0 := by
      simp only [map_sub, map_mul]; linear_combination h
    have b : x * y ^ 2 - y = 0 := by_contra fun b => hw ⟨-(x * y ^ 128 - x ^ 128) / (x * y ^ 2 - y), by
      rw [map_div₀, map_neg, div_eq_iff ((map_ne_zero _).2 b)]; linear_combination -e⟩
    rw [b, map_zero, mul_zero, add_zero, map_eq_zero] at e
    exact ⟨sub_eq_zero.1 e, sub_eq_zero.1 b⟩
  · rintro ⟨a, b⟩
    have a' := congrArg (algebraMap E B) a
    have b' := congrArg (algebraMap E B) b
    simp only [map_mul] at a' b'
    linear_combination a' + w * b'
end LoggedLedger.ApprovalProof
