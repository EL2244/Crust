import SearchToDecision.Labels.Subtraction
import SearchToDecision.Analysis.NoiseSpectrum

/-!
# Different subtractions often give different values

The values of `y` at two subtracted codes are weakly correlated, so their difference has a variance comparable to that of `y`.
If the fourth moment of `y` is small, the Paley–Zygmund inequality shows that the difference is noticeable on a constant
fraction of the codes. This is the first paragraph of the proof of Lemma 8.1(b).
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

/-- The Paley–Zygmund inequality for a square. -/
theorem le_pr_sq_of_moments {Ω : Type*} (μ : Law Ω) (Δ : Ω → ℝ) {v K : ℝ} (pos : 0 < v) (second : v ≤ μ.ex fun x => Δ x ^ 2)
    (fourth : (μ.ex fun x => Δ x ^ 4) ≤ K * v ^ 2) : 1 / (4 * K) ≤ μ.pr fun x => v / 2 ≤ Δ x ^ 2 := by
  have squares := pow_le_pow_left₀ pos.le second 2
  have jensen := μ.ex_sq_le fun x => Δ x ^ 2
  have main := μ.paley_zygmund (fun x => Δ x ^ 2) (θ := 1 / 2) (pos.le.trans second) (by norm_num) (by norm_num)
  simp only [← pow_mul] at jensen main
  calc 1 / (4 * K)
      = (1 - 1 / 2) ^ 2 * v ^ 2 / (K * v ^ 2) := by field
    _ ≤ (1 - 1 / 2) ^ 2 * (μ.ex fun x => Δ x ^ 2) ^ 2 / μ.ex fun x => Δ x ^ 4 :=
        div_le_div₀ (by positivity) (by linarith) (by linarith [pow_pos pos 2]) fourth
    _ ≤ _ := main.trans (μ.pr_mono fun x large => by linarith)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] {y : Matrix ρ ι F → ℝ}
  {g : MonomialMap F ((Unit ⊕ Unit) ⊕ ι)}

theorem le_mean_sq_difference (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1) (hg : g.ChangesSubtraction) :
    Var y / 2 - 2 * (card F / (card F : ℝ) ^ card ρ) ≤
      𝔼 W, (subtracted Unit y W - subtracted Unit y (W * g.matrix)) ^ 2 := by
  have correlation := sq_mean_subtracted_mul_le hy bound hg
  rw [Fintype.card_unit, pow_one] at correlation
  have norm := mean_comp_onSubcode hy (1 : Matrix Unit Unit F) (· ^ 2) (zero_pow two_ne_zero)
  have loss : ℙ[P : Matrix (Unit ⊕ ρ) Unit F, P.rank ≠ card Unit] * (𝔼 Y, y Y ^ 2) ≤ card F / (card F : ℝ) ^ card ρ := by
    grw [ex_sq_le_one _ bound, mul_one, pr_dependent_le]
    gcongr
    exact Nat.one_le_cast.2 Fintype.card_pos
  replace correlation := two_mul_le_add_of_sq_le_mul (add_nonneg (mean_mul_T_nonneg y 1) (by positivity))
    (Law.ex_nonneg _ _ fun _ => sq_nonneg _) correlation
  simp only [sub_sq, Law.ex_add, Law.ex_sub, mul_assoc, Law.ex_const_mul]
  rw [mean_mul_unit g.isUnit_matrix fun W => subtracted Unit y W ^ 2]
  linarith only [correlation, norm, loss, half_variance_le y one_pos]

theorem mean_fourth_difference_le (hy : RowInvariant y) (g : MonomialMap F ((Unit ⊕ Unit) ⊕ ι)) :
    𝔼 W, (subtracted Unit y W - subtracted Unit y (W * g.matrix)) ^ 4 ≤ 16 * 𝔼 Y, y Y ^ 4 := by
  have pointwise (a b : ℝ) : (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
    linarith only [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg ((a + b) ^ 2)]
  have moment := mean_comp_onSubcode hy (1 : Matrix Unit Unit F) (· ^ 4) (zero_pow four_ne_zero)
  refine (Law.ex_mono _ fun W => pointwise _ _).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, mean_mul_unit g.isUnit_matrix fun W => subtracted Unit y W ^ 4]
  linarith only [moment, mul_nonneg (Law.pr_nonneg (unif (Matrix (Unit ⊕ ρ) Unit F)) fun P => P.rank ≠ card Unit)
    (Law.ex_nonneg (unif _) (fun Y => y Y ^ 4) fun _ => by positivity)]

/-- If the variance of `y` is not due to rare codes, its values at two subtracted codes differ with constant probability. -/
theorem subtractions_differ (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1) (hg : g.ChangesSubtraction) {κ : ℝ}
    (noticeable : 8 * card F / (card F : ℝ) ^ card ρ ≤ Var y) (fourth : 𝔼 Y, y Y ^ 4 ≤ κ * Var y ^ 2) :
    1 / (1024 * κ) ≤ ℙ[W, Var y / 8 ≤ (subtracted Unit y W - subtracted Unit y (W * g.matrix)) ^ 2] := by
  have pos : 0 < Var y := lt_of_lt_of_le (by positivity) noticeable
  rw [mul_div_assoc] at noticeable
  rw [show 1024 * κ = 4 * (256 * κ) by ring, show Var y / 8 = Var y / 4 / 2 by ring]
  refine le_pr_sq_of_moments _ _ (by positivity) ?_ ?_
  · linarith only [noticeable, le_mean_sq_difference hy bound hg]
  · linarith only [fourth, mean_fourth_difference_le hy g]

end SearchToDecision
