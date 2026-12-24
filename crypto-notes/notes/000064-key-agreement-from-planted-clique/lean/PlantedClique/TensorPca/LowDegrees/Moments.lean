import CliqueToHypergraph.Signs.Basic
import PlantedClique.Gaussians.Averages
import PlantedClique.TensorPca.Tame
import Shared.Probability.Concentration.Moments

/-!
# In any one direction, a tame vector is not much longer than its weight

This takes the place of Step 1 of Lemma 14.9, and it needs no assumption. The law of a tame vector is the same for every
secret, so we may take the secret at random. Two random secrets have an inner product of about `1 / √n`. So the mean of
`x ⊗ ⋯ ⊗ x`, with `P` legs, has length `O(n ^ (-P / 4))`, which cancels the threshold. The paper makes the same
calculation for the low degrees of the likelihood ratio.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Matrix MeasureTheory

variable {I : Type} [Fintype I] {n j : ℕ} {Λ : ℝ} {μ : Random (I → ℝ)}

/-- The constant in that `O(·)`, for `j` pairs of legs. It comes from Khintchine's inequality. -/
def meanConstant (j : ℕ) : ℝ := √(2 * (2 * j / Real.exp 1) ^ j)

/-- For a secret with random signs, the mean of the spike is short. -/
theorem exists_short_mean (hn : 0 < n) (j : ℕ) : ∃ X : Law (Fin n → ℝ), (∀ x ∈ X.support, x ⬝ᵥ x = 1) ∧
    √n ^ j * l2Norm (fun c => X.ex fun x => tensorPower (2 * j) x c) ≤ meanConstant j := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let secret (y : Fin n → Bool) (v : Fin n) := sgn (y v) / √n
  have overlap (y y' : Fin n → Bool) : secret y ⬝ᵥ secret y' = ∑ v, sgn (y v) / n * sgn (y' v) :=
    sum_congr rfl fun v _ => by rw [div_mul_div_comm, Real.mul_self_sqrt pos.le, mul_div_right_comm]
  refine ⟨((unif Bool).iid (Fin n)).map secret, fun x mem => ?_, Real.le_sqrt_of_sq_le ?_⟩
  · obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 mem
    simp [overlap, div_mul_eq_mul_div, hn.ne']
  -- The squared length of the mean is a moment of the inner product of two independent secrets.
  have two_secrets (X : Law (Fin n → ℝ)) : l2Norm (fun c => X.ex fun x => tensorPower (2 * j) x c) ^ 2
      = X.ex fun x => X.ex fun x' => (x ⬝ᵥ x') ^ (2 * j) := by
    simp only [← tensorPower_dotProduct, ← dotProduct_self_eq_l2Norm_sq]
    simp only [dotProduct, Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const]
  rw [mul_pow, pow_right_comm, Real.sq_sqrt pos.le, two_secrets, ← le_div_iff₀' (by positivity)]
  simp only [Law.ex_map, overlap]
  refine Law.ex_le_const _ fun y => (Law.khintchine_upper (μ := unif Bool) (v := 1 / n) sgn_sq
    (by simp [ex_unif_bool]) univ (fun v => sgn (y v) / n) (by positivity) (le_of_eq ?_) j).trans_eq ?_
  · simp only [div_pow, sgn_sq, sum_const, card_fin, nsmul_eq_mul]
    field_simp
  · rw [mul_div_assoc 2 (_ ^ j), ← div_pow]
    ring

theorem Tame.integrable_dotProduct (h : Tame n j Λ μ) (hn : 0 < n) (u : I → ℝ) : Integrable (u ⬝ᵥ ·) μ.toMeasure :=
  .of_bound (by fun_prop) (l2Norm u * (Λ * √n ^ j)) <| (h.ae_l2Norm_le hn).mono fun S short => by
    grw [Real.norm_eq_abs, abs_dotProduct_le, short]

/-- The mean of a tame vector is short. -/
theorem Tame.ex_dotProduct_le (h : Tame n j Λ μ) (hn : 0 < n) (hΛ : 0 ≤ Λ) (u : I → ℝ) :
    μ.ex (u ⬝ᵥ ·) ≤ Λ * l2Norm u * meanConstant j := by
  obtain ⟨A, small, same⟩ := h
  obtain ⟨X, units, short⟩ := exists_short_mean hn j
  have bound (w) : A.MeanLE (fun a => u ⬝ᵥ a *ᵥ w) (Λ * l2Norm u * (√n ^ j * l2Norm w)) :=
    .of_bounded (small.mono fun a ha => (abs_dotProduct_mulVec_le u a w).trans <| by
      rw [mul_mul_mul_comm, ← mul_assoc]; gcongr)
  calc _ = X.ex fun x => A.ex fun a => u ⬝ᵥ a *ᵥ tensorPower _ x :=
        (X.ex_const _).symm.trans (X.ex_congr_support fun x mem => by rw [same x (units x mem), A.ex_map])
    _ = A.ex fun a => u ⬝ᵥ a *ᵥ fun c => X.ex fun x => tensorPower (2 * j) x c := by
        rw [Random.law_ex_comm X fun x _ => (bound _).integrable]
        simp only [dotProduct, Matrix.mulVec, Law.ex_sum, Law.ex_const_mul]
    _ ≤ _ := (le_abs_self _).trans ((bound _).abs_ex_le.trans (by gcongr))

/-- The component of a tame vector in a given direction is `O(Λ)` in every even moment. For such a moment is a component
of the mean of a tensor power, which is tame too. -/
theorem tame_moments (j q : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (I : Type) [Fintype I] (n : ℕ) (Λ : ℝ) (μ : Random (I → ℝ))
    (u : I → ℝ), 0 < n → 0 ≤ Λ → Tame n j Λ μ → l2Norm u ≤ 1 →
      μ.MeanLE (fun S => (u ⬝ᵥ S) ^ (2 * q)) (c * Λ ^ (2 * q)) := by
  obtain ⟨c, large⟩ := exists_nat_gt (meanConstant (2 * q * j))
  refine ⟨c, Nat.cast_pos.1 ((Real.sqrt_nonneg _).trans_lt large), fun I _ n Λ μ u hn hΛ h hu => ?_⟩
  have integrable := (h.power (2 * q)).integrable_dotProduct hn (tensorPower _ u)
  have mean := (h.power (2 * q)).ex_dotProduct_le hn (by positivity) (tensorPower _ u)
  rw [μ.toMeasure_map, integrable_map_measure (by fun_prop) (by fun_prop)] at integrable
  rw [μ.ex_map] at mean
  simp only [Function.comp_def, tensorPower_dotProduct, l2Norm_tensorPower] at integrable mean
  refine .of_nonneg integrable (fun _ => (even_two_mul q).pow_nonneg _) ?_
  grw [mean, large.le, hu]
  simp [mul_comm]

end PlantedClique.Pca
