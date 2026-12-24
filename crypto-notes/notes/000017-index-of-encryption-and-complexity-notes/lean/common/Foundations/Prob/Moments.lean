import Foundations.Prob.Part

/-! The sign character of a bit, correlations, and the variance of sums of pairwise independent samples. -/

noncomputable section

namespace Pke

/-- The sign character: `-1` for the bit 1, and `1` for the bit 0. -/
def F2.sign (b : F2) : ℝ := if b = 1 then -1 else 1

@[simp] theorem F2.sign_zero : F2.sign 0 = 1 := by simp [F2.sign]
@[simp] theorem F2.sign_one : F2.sign 1 = -1 := by simp [F2.sign]

theorem F2.sign_add (a b : F2) : F2.sign (a + b) = F2.sign a * F2.sign b := by
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

theorem F2.abs_sign (b : F2) : |F2.sign b| = 1 := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp

theorem F2.sum_sign {ι : Type} [Fintype ι] (b : ι → F2) :
    ∑ i, F2.sign (b i) = Fintype.card ι - 2 * (Finset.univ.filter fun i => b i = 1).card := by
  have one (i : ι) : F2.sign (b i) = 1 - 2 * if b i = 1 then 1 else 0 := by
    rcases F2.eq_zero_or_one (b i) with h | h <;> norm_num [h]
  simp only [one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

section Correlation
variable {α κ : Type} (μ : Law α)

/-- The correlation of `C` and `f` is one minus twice the probability that they differ. -/
theorem Law.ex_sign_add (C f : α → F2) : (μ.ex fun a => F2.sign (C a + f a)) = 1 - 2 * μ.pr fun a => C a ≠ f a := by
  have one (a b : F2) : F2.sign (a + b) = 1 - 2 * if a ≠ b then 1 else 0 := by
    rw [F2.sign_add]
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num
  simp only [one, μ.ex_sub, μ.ex_const, μ.ex_const_mul, μ.pr_eq]

/-- The correlation of `σ` with bounded functions of a statistic `c` is maximised by a sign-valued function. -/
theorem Law.exists_abs_ex_comp_mul_le {c : α → κ} {S : Finset κ} (hc : ∀ a, c a ∈ S) (σ : α → ℝ) :
    ∃ φ : κ → F2, ∀ (h : κ → ℝ) (ρ : ℝ), (∀ k, |h k| ≤ ρ) →
      |μ.ex fun a => h (c a) * σ a| ≤ ρ * μ.ex fun a => F2.sign (φ (c a)) * σ a := by
  classical
  let A (k : κ) : ℝ := μ.ex fun a => if c a = k then σ a else 0
  let φ (k : κ) : F2 := if A k < 0 then 1 else 0
  have hφ (k : κ) : F2.sign (φ k) * A k = |A k| := by
    by_cases hk : A k < 0
    · simp [φ, hk, abs_of_neg hk]
    · simp [φ, hk, abs_of_nonneg (not_lt.1 hk)]
  refine ⟨φ, fun h ρ hρ => ?_⟩
  calc |μ.ex fun a => h (c a) * σ a| = |∑ k ∈ S, h k * A k| := by rw [μ.ex_comp_mul hc]
    _ ≤ ∑ k ∈ S, ρ * |A k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hρ k) (abs_nonneg _)
    _ = ρ * μ.ex fun a => F2.sign (φ (c a)) * σ a := by
      rw [μ.ex_comp_mul hc fun k => F2.sign (φ k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => congrArg (ρ * ·) (hφ k).symm

end Correlation

variable {ι Ξ Ω : Type} [Fintype ι] [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω]

/-- Every single sample is uniform, and every two distinct samples are jointly uniform. -/
structure PairwiseUniform {ι : Type} (X : ι → Ξ → Ω) : Prop where
  one : ∀ i, law (X i) = unif Ω
  pair : Pairwise fun i j => (law fun ξ => (X i ξ, X j ξ)) = unif (Ω × Ω)

/-- The coordinates of a uniform family are pairwise uniform. -/
theorem pairwiseUniform_apply : PairwiseUniform fun i (ω : ι → Ω) => ω i := by
  classical
  refine ⟨law_apply, fun i j hij => ?_⟩
  exact (isPart_update i).law_pair (law_apply j) (fun ω a => Function.update_of_ne hij.symm ..) fun ω => by simp

/-- For pairwise independent samples of a variable of mean zero, the variance of the sum is the number of samples
times the variance of one. -/
theorem PairwiseUniform.ex_sum_sq {X : ι → Ξ → Ω} (h : PairwiseUniform X) {z : Ω → ℝ}
    (h0 : (unif Ω).ex z = 0) :
    ((unif Ξ).ex fun ξ => (∑ i, z (X i ξ)) ^ 2) = Fintype.card ι * (unif Ω).ex fun a => z a ^ 2 := by
  classical
  have pair (i j : ι) : ((unif Ξ).ex fun ξ => z (X i ξ) * z (X j ξ)) =
      if i = j then (unif Ω).ex fun a => z a ^ 2 else 0 := by
    split_ifs with hij
    · simp only [← h.one j, hij, sq]
      rfl
    · refine (congrArg (·.ex fun p => z p.1 * z p.2) (h.pair hij)).trans ?_
      simp only [unif_prod, Law.ex_bind, Law.ex_map, Law.ex_const_mul, h0, mul_zero, Law.ex_const]
  simp only [sq (∑ _, _), Finset.sum_mul_sum, Law.ex_sum, pair]
  simp

/-- For a variable bounded by 1, the expected distance between the mean of `M ^ 2` independent samples and the
expectation is at most `1 / M`. -/
theorem ex_abs_mean_sub_le {u : Ω → ℝ} (hu : ∀ a, |u a| ≤ 1) {M : ℕ} (hM : 0 < M) (hι : Fintype.card ι = M ^ 2) :
    ((unif (ι → Ω)).ex fun ω => |(∑ i, u (ω i)) / M ^ 2 - (unif Ω).ex u|) ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set T := (unif Ω).ex u
  have variance : ((unif Ω).ex fun a => (u a - T) ^ 2) ≤ 1 := Law.ex_sub_ex_sq_le _ hu
  have total : ((unif (ι → Ω)).ex fun ω => (∑ i, (u (ω i) - T)) ^ 2) ≤ M ^ 2 := by
    rw [pairwiseUniform_apply.ex_sum_sq (z := fun a => u a - T) (by rw [Law.ex_sub, Law.ex_const, sub_self]), hι,
      Nat.cast_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) variance
  have mean (ω : ι → Ω) : (∑ i, u (ω i)) / M ^ 2 - T = (∑ i, (u (ω i) - T)) / M ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul, Nat.cast_pow]
    field_simp
  have abs_le_sq (v : ℝ) : |v| ≤ 1 / (2 * M) + M / 2 * v ^ 2 := by
    have : 1 / (2 * M) + M / 2 * |v| ^ 2 - |v| = (M * |v| - 1) ^ 2 / (2 * M) := by
      field_simp
      ring
    rw [← sq_abs, ← sub_nonneg, this]
    positivity
  calc ((unif (ι → Ω)).ex fun ω => |(∑ i, u (ω i)) / M ^ 2 - T|)
      ≤ (unif (ι → Ω)).ex fun ω => 1 / (2 * M) + 1 / (2 * M ^ 3) * (∑ i, (u (ω i) - T)) ^ 2 :=
        Law.ex_mono _ fun ω => (abs_le_sq _).trans_eq (by rw [mean]; field_simp)
    _ ≤ 1 / (2 * M) + 1 / (2 * M ^ 3) * M ^ 2 := by
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
        gcongr
    _ = 1 / M := by
        field_simp
        ring

end Pke
