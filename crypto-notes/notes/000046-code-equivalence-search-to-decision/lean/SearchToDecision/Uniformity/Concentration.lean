import SearchToDecision.Labels.Common
import SearchToDecision.Invariants.Concentrated

/-!
# Every invariant is concentrated (first half of Lemma 11.2)

If an invariant takes two separated values on constant fractions of the codes, a threshold between them is a common invariant.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- An invariant of constant variance is common. So there is none, unless there is a weak solver. -/
theorem no_constant_variance (h : ℕ) {v : ℝ} (pos : 0 < v) : ∀ᶠ X in hard F A,
    ∀ (y : X.Mat → ℝ) (B : Finset X.Col), X.Invariant y B X.s → B.card ≤ h → Var y < v := by
  filter_upwards [no_common_invariant F A h 1 (1 / v ^ 2), of_large (large_le_length F A (1 / v))]
    with X no_common long y B hy few
  refine lt_of_not_ge fun varies => no_common y B hy few ⟨by grw [pow_one, ← long, one_div_one_div, varies], ?_⟩
  calc 𝔼 Y, y Y ^ 4 ≤ 1 := Law.ex_le_const _ fun Y => by grw [← Even.pow_abs (by decide), hy.abs_le Y, one_pow]
    _ = 1 / v ^ 2 * v ^ 2 := by field_simp
    _ ≤ 1 / v ^ 2 * Var y ^ 2 := by gcongr

/-- **Lemma 11.2 (concentration).** Unless there is a weak solver, every invariant is nearly constant on most codes. -/
theorem concentration (h a : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ X in hard F A,
    ∀ (y : X.Mat → ℝ) (B : Finset X.Col), X.Invariant y B X.s → B.card ≤ h →
      ∃ z, ℙ[Y, 1 / X.N ^ a < |y Y - z|] ≤ γ := by
  filter_upwards [hard_resize (no_constant_variance F A h (v := γ / 32) (by positivity)) ((a + 1) * 3 + 1),
    of_large (large_one_le_s F A), of_large (large_le_length F A 1000)] with X small hs long y B hy few
  have one_le := X.one_le_length
  have τ_pos : (0 : ℝ) < 1 / X.N ^ (a + 1) := by positivity
  have τ_le : (1 / X.N ^ (a + 1) : ℝ) ≤ 1 / 4 := by
    grw [← le_self_pow₀ one_le a.add_one_ne_zero, ← long]
    norm_num
  suffices Concentrated (1 / X.N ^ (a + 1)) γ y from
    this.imp fun z => le_trans <| Law.pr_mono _ fun Y => (one_div_pow_le_one_div_pow_of_le one_le a.le_succ).trans_lt
  by_contra spread
  obtain ⟨t, varies⟩ := exists_threshold_variance hy.abs_le τ_pos τ_le hγ.le spread
  have cost : 1000 / (1 / X.N ^ (a + 1)) ^ 3 * X.s ≤ X.N ^ ((a + 1) * 3 + 1) * X.s := by
    grw [long, one_div_pow, div_div_eq_mul_div, div_one, ← pow_mul, ← pow_succ']
  exact (small _ (by bound) le_rfl _ B ((hy.threshold hs t τ_pos (by linarith only [τ_le])).mono cost) few).not_ge varies

end SearchToDecision
