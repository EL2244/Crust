import MerklePuzzles.Cost.Parameters

/-!
# Probabilities that are at least a small negative power of `n`

A reduction repeats an attack often enough to make up for its small chance of success. So the bound on this chance has
to be a number that the model can compute.
-/

noncomputable section
namespace MerklePuzzles
open Filter

variable [Scale] [Model] {good : Filter ℕ} {x y : ℝ} {p p' ε : ℕ → ℝ}

/-- A real power of `n` is below one that can be computed, with a slightly larger exponent. -/
theorem exists_param_between (nonneg : 0 ≤ x) (lt : x < y) :
    ∃ A, Param A ∧ Grows A y ∧ ∀ N, 0 < A N ∧ (scale N : ℝ) ^ x ≤ A N := by
  obtain ⟨σ, lower, upper⟩ := exists_rat_btwn lt
  have nonneg' := nonneg.trans lower.le
  refine ⟨_, param_approxPow nonneg', (grows_approxPow nonneg').mono upper.le, fun N => ⟨NeZero.pos _, ?_⟩⟩
  rcases le_total (scale N : ℝ) 1 with small | one
  · exact (Real.rpow_le_one (Nat.cast_nonneg _) small nonneg).trans (Nat.one_le_cast.2 Nat.one_le_two_pow)
  · exact (Real.rpow_le_rpow_of_exponent_le one lower.le).trans (rpow_le_approxPow nonneg' _)

/-- Rounding up to a power of two. -/
theorem exists_two_pow_ge (m : ℕ → ℕ) [Param m] (grows : Grows m x) :
    ∃ h, Param h ∧ Small h ∧ Grows (fun N => 2 ^ h N) x ∧ ∀ N, m N ≤ 2 ^ h N :=
  ⟨_, param_digitCount (fun _ => 2) m fun _ => le_rfl, inferInstance, grows.round_up _,
    fun _ => (lt_pow_digitCount le_rfl _).le⟩

/-- `p ≥ n ^ (-x - o(1))` at the `good` lengths, with a bound that can be computed. -/
def Noticeable (good : Filter ℕ) (x : ℝ) (p : ℕ → ℝ) : Prop :=
  ∃ A, Param A ∧ Grows A x ∧ (∀ N, 0 < A N) ∧ ∀ᶠ N in good, 1 / (A N : ℝ) ≤ p N

namespace Noticeable

/-- A negative power is noticeable, with any larger exponent. -/
theorem of_rpow (large : good ≤ atTop) (nonneg : 0 ≤ x) (lt : x < y) (h : ∀ᶠ N in good, (scale N : ℝ) ^ (-x) ≤ p N) :
    Noticeable good y p := by
  obtain ⟨A, param, grows, bound⟩ := exists_param_between nonneg lt
  refine ⟨A, param, grows, fun N => (bound N).1, ?_⟩
  filter_upwards [h, eventually_one_le_scale.filter_mono large] with N h one
  rw [Real.rpow_neg (by positivity), ← one_div] at h
  exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) (bound N).2).trans h

/-- A negligible term and a factor `n ^ o(1)` do not matter. -/
theorem of_le (h : Noticeable good x p) (large : good ≤ atTop) (C : ℕ → ℕ) [Param C] [Small C] (pos : ∀ N, 0 < C N)
    (small : Negligible ε) (le : ∀ᶠ N in atTop, p N ≤ ε N + C N * p' N) : Noticeable good x p' := by
  obtain ⟨A, _, grows, posA, h⟩ := h
  refine ⟨fun N => 2 * A N * C N, inferInstance, Grows.infer,
    fun N => Nat.mul_pos (Nat.mul_pos two_pos (posA N)) (pos N), ?_⟩
  have small := (small.mul grows.poly).eventually_le (p := 1 / 2) (by norm_num)
  filter_upwards [h, le.filter_mono large, small.filter_mono large] with N h le small
  have hA : (0 : ℝ) < A N := Nat.cast_pos.2 (posA N)
  have hC : (0 : ℝ) < C N := Nat.cast_pos.2 (pos N)
  have := (div_le_iff₀ hA).1 (h.trans le)
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem sq (h : Noticeable good x p) : Noticeable good (2 * x) fun N => p N ^ 2 := by
  obtain ⟨A, _, _, pos, h⟩ := h
  refine ⟨fun N => A N * A N, inferInstance, Grows.infer, fun N => Nat.mul_pos (pos N) (pos N), h.mono fun N h => ?_⟩
  rw [Nat.cast_mul, ← one_div_mul_one_div, ← pow_two]
  exact pow_le_pow_left₀ (by positivity) h 2

end Noticeable
end MerklePuzzles
