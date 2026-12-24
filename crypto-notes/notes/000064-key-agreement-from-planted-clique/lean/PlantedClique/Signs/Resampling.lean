import PlantedClique.Signs.Definitions
import Shared.Probability.Concentration.Moments

/-!
# Adding a vector to noise by resampling a few signs (Lemma 13.3)

A noisy copy of `u` is not exactly `u` plus independent noise. But it can be made from uniform signs by changing so few
of them that the difference hardly matters. The paper resamples a fraction δ = m⁻⁵⁰⁰ of K′ signs.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {I : Type} [Fintype I] {K : ℕ} {δ : ℝ} {u : I → ℝ}

/-- Each of the signs `ε` is replaced, with probability `δ`, by a fresh sign of mean u / (δ √K). The definition gives
the mean of the result, which is the same thing if |u| ≤ δ √K. -/
def resample (δ : ℝ) (u : I → ℝ) (ε : I × Fin K → Bool) : Law (I × Fin K → Bool) :=
  signs fun q => (1 - δ) * sgn (ε q) + u q.1 / √K

omit [Fintype I] in
/-- Under that condition the mean is not clipped. -/
private theorem abs_mean_le (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (small : ∀ i, |u i| ≤ δ * √K) (i : I) (b : Bool) :
    |(1 - δ) * sgn b + u i / √K| ≤ 1 := (abs_add_le _ _).trans <| by
  rw [abs_mul, abs_sgn, abs_of_nonneg (sub_nonneg.2 h₁), abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith [div_le_of_le_mul₀ (Real.sqrt_nonneg K) h₀ (small i)]

/-- **Lemma 13.3.** From uniform signs this gives Sg_K(u). -/
theorem unif_bind_resample (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (small : ∀ i, |u i| ≤ δ * √K) :
    (unif (I × Fin K → Bool)).bind (resample δ u) = spread K u := by
  rw [unif_fun]
  refine (pi_bind_signs _ (m := fun (q : I × Fin K) b => (1 - δ) * sgn b + u q.1 / √K)
    fun q b _ => abs_mean_le h₀ h₁ small q.1 b).trans (congrArg _ (funext fun q => ?_))
  rw [ex_unif_bool, sgn_true, sgn_false]
  ring

/-- **Lemma 13.3.** Each sum changes by its entry of `u`, up to an error of mean square at most 2 δ. -/
theorem ex_resample_sq_le (hK : 0 < K) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (small : ∀ i, |u i| ≤ δ * √K) (i : I) :
    ((unif (I × Fin K → Bool)).ex fun ε => (resample δ u ε).ex fun y => (rowSum y i - rowSum ε i - u i) ^ 2)
      ≤ 2 * δ := by
  -- The pairs of an old and a new sign are independent, and each contributes a centered error.
  let pair (q : I × Fin K) := (unif Bool).bind fun b => (randomSign ((1 - δ) * sgn b + u q.1 / √K)).map (b, ·)
  let error (q : I × Fin K) (z : Bool × Bool) := sgn z.2 - sgn z.1 - u q.1 / √K
  have moments (q) : (pair q).ex (error q) = 0 ∧ ((pair q).ex fun z => error q z ^ 2) ≤ 2 * δ := by
    simp only [pair, error, Law.ex_bind, Law.ex_map, ex_randomSign, clip_of_abs_le (abs_mean_le h₀ h₁ small _ _)]
    simp only [ex_unif_bool, sgn_true, sgn_false]
    exact ⟨by ring, by linarith [sq_nonneg (u q.1 / √K)]⟩
  have pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have total (ε y : I × Fin K → Bool) :
      rowSum y i - rowSum ε i - u i = (∑ q ∈ {i} ×ˢ univ, error q (ε q, y q)) / √K := by
    have shift : K * (u i / √K) / √K = u i := by
      rw [mul_div_assoc, div_div, Real.mul_self_sqrt pos.le, mul_div_cancel₀ _ pos.ne']
    simp only [sum_product, sum_singleton, error, sum_sub_distrib, rowSum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, shift]
  calc _ = ((Law.pi pair).ex fun z => (∑ q ∈ {i} ×ˢ univ, error q (z q)) ^ 2) / K := by
        simp only [total, div_pow, Real.sq_sqrt pos.le, Law.ex_div_const]
        simp only [pair, resample, signs, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map, unif_fun]
    _ ≤ _ := by
        rw [Law.ex_pi_sum_sq pair _ error fun q _ => (moments q).1, div_le_iff₀' pos]
        exact (sum_le_sum fun q _ => (moments q).2).trans (by simp)

end PlantedClique
