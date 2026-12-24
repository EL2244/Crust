import Statements
/-! The toy instance at the parameter sets 1 to 3 of Section 7. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
theorem instance_section7 : ∀ r ∈ rowsByRounds.take 3,
    Instance 16 8 r.μ r.k₀ r.dd r.t r.s 64 1024 (1 - 1 / 2 ^ 112) (1 / 2 ^ 109) := fun r hr => by
  have h := rows_hold r (by simp [List.mem_of_mem_take hr])
  have a : 1 ≤ r.k₀ ∧ 1 ≤ r.dd ∧ r.t ≤ 64 ∧ r.ℓ = 65536 ∧ 1000 * 119 ≤ r.b1 ∧ 1000 * 113 ≤ r.b6 ∧
      1000 * 110 ≤ r.b7 := by clear h; revert r; decide
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  have : Nonempty (Theta (ZMod 2) (Kf 16 8)) := Fintype.card_pos_iff.1 (by
    have := theta_ge (b := 16) (g := 8) (a := 6) (by norm_num) (by norm_num)
    norm_num at this
    omega)
  rw [show (1 - 1 / 2 ^ 112 : ℝ) = 1 - 2 ^ 16 / 2 ^ (16 * 8) by norm_num]
  refine inst_gen (by norm_num) h.sizes.hμ a1 a2 a3 (by norm_num) (by norm_num)
    fun x y τ hτ pt i₀ j₀ a 𝓘 iM => ⟨_, _, _, _, modulus_row_knowledge_b16 r h (ZMod.card 2) (cardB (by norm_num))
      (cardK 8 (by norm_num)) x y _ hτ 𝓘 iM pt (by simp [a4]) id (near_id_any (le_add_of_nonneg_right (by positivity))),
      fun i => ?_, ?_⟩
  · unfold Row.errs
    simp only [bits, toy, Nat.cast_zero, zero_div]
    split <;> positivity
  · simp only [Row.errs, toy, Nat.cast_zero, zero_div]
    have := bits_le a5; have := bits_le a6; have := bits_le a7
    linarith
end ClaimLayer.LayerProofs
#print axioms ClaimLayer.LayerProofs.instance_section7
