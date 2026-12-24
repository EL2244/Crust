import ThreeQueryLCC.Statements
import ThreeQueryLCC.Constructions.ReedMuller
import ThreeQueryLCC.Correctors.ThreeQueries
import ThreeQueryLCC.Linear.FiniteField

/-!
# Reed–Muller codes are optimal

Theorems 1.2 and 1.3 as a comparison with the quadratic Reed–Muller code, and Theorem 1.2 as a bound on the length.
-/

namespace ThreeQueryLCC

open Real
open Fintype (card)

/-- In `r` variables, the length has logarithm `Θ(r)`, and a quadratic polynomial has at least `r² / 2` coefficients. -/
theorem reedMullerIsOptimal : ReedMullerIsOptimal := fun F _ _ _ ρ four hρ small => by
  obtain ⟨K, bound⟩ := threeQueryBound
  obtain ⟨K', bound'⟩ := finiteFieldBound
  have field : 0 ≤ log₂ (card F) := logb_nonneg one_lt_two (mod_cast Fintype.card_pos)
  obtain ⟨B, nonneg, all, linear⟩ :
      ∃ B : ℝ, 0 ≤ B ∧ exp (K * card F ^ 3 / ρ) ≤ B ∧ K' * card F / ρ * log₂ (card F) ≤ B :=
    ⟨max _ _, (exp_pos _).le.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨2 * B * log₂ (card F), fun r hr => ?_⟩
  obtain ⟨dim, correctable⟩ := reedMullerIsCorrectable F r 2 four
  have positions : Fin (card F ^ r) ≃ (Fin r → F) := Fintype.equivOfCardEq (by simp)
  have long : 2 ≤ card F ^ r := Nat.one_lt_pow (by omega) (by omega)
  have coefficients : (r : ℝ) ^ 2 / 2 ≤ (r + 2).choose 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    linarith [r.cast_nonneg (α := ℝ)]
  have compare : B * log₂ (card F ^ r : ℕ) ^ 2 ≤
      2 * B * log₂ (card F) * bits (LinearCode.reedMuller (Fin r) F 2 : Set ((Fin r → F) → F)) := calc
    _ = 2 * B * log₂ (card F) ^ 2 * (r ^ 2 / 2) := by rw [Nat.cast_pow, logb_pow]; ring
    _ ≤ 2 * B * log₂ (card F) ^ 2 * (r + 2).choose 2 := by gcongr
    _ = _ := by rw [bits_linear, dim]; ring
  refine ⟨(correctable ρ).mono (by push_cast; linarith), fun C lcc => le_trans ?_ compare,
    fun ε C beats lcc => le_trans ?_ compare⟩
  · exact (bits_rename positions).ge.trans ((bound F _ ρ _ long hρ (by linarith) (lcc.rename positions)).trans
      (by gcongr))
  · calc _ = bits (C.restrict positions : Set (Fin (card F ^ r) → F)) := (bits_rename positions).symm
      _ ≤ K' * card F / ρ * log₂ (card F ^ r : ℕ) ^ 2 * log₂ (card F) := by
        rw [bits_linear]
        gcongr
        exact bound' F _ ρ ε _ long hρ (by linarith) beats (lcc.rename positions)
      _ ≤ _ := by rw [mul_right_comm]; gcongr

theorem threeQueryLength : ThreeQueryLength := fun A _ _ _ ρ hρ hρ1 => by
  obtain ⟨K, bound⟩ := threeQueryBound
  have pos := sqrt_pos.2 (exp_pos (K * card A ^ 3 / ρ))
  refine ⟨_, inv_pos.2 pos, fun k n encode hn lcc => ?_⟩
  have long : (2 : ℝ) ≤ n := mod_cast hn
  have stores : bits (Set.range encode) = k := by
    rw [bits, Nat.card_range_of_injective encode.injective, ← logb_two_two_pow k]
    simp
  rw [← le_logb_iff_rpow_le one_lt_two (by linarith), inv_mul_le_iff₀ pos,
    ← sqrt_sq (logb_nonneg one_lt_two (one_le_two.trans long)), ← sqrt_mul (exp_pos _).le, ← stores]
  exact sqrt_le_sqrt (bound A n ρ _ hn hρ hρ1 lcc)

end ThreeQueryLCC
