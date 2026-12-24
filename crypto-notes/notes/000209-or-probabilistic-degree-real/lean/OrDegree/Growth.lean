import OrDegree.Growth.Mean
import OrDegree.Growth.Value

/-!
# Section 4: supports grow slowly

The function `g` is large wherever escape is likely (Lemma 4.3), and its mean is little more than `μ B` (Lemma 4.2). This
is the step that fails modulo a prime.
-/

namespace OrDegree

open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ℝ} {k : ℕ} {B : Set (ι → Bool)} {p : ι → ℝ}

/-- The choice `ρ = tanh s`, that is, `t = exp (-2 s)`, makes `1 / ρ² - 1` equal to `1 / sinh² s`. -/
theorem inv_correlation_sq {s : ℝ} (hs : 0 < s) : (correlation (exp s ^ 2)⁻¹ ^ 2)⁻¹ - 1 = 1 / sinh s ^ 2 := by
  have : exp s ^ 2 - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ (one_lt_exp_iff.2 hs) two_ne_zero)).ne'
  have := exp_pos s
  rw [correlation, sinh_eq, exp_neg]
  field_simp
  ring

/-- **Lemma 2.1 (growth of supports).** -/
theorem ex_μ_cylinder_le (hB : IsSupport k B) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i, p i ∈ Set.Icc 0 η) :
    ((independentSubset p).ex fun R => μ (cylinder B R)) ≤ exp (3 * k * η ^ (1 / 3 : ℝ)) * μ B := by
  obtain rfl | pos := hη.1.eq_or_lt
  · obtain rfl : p = 0 := funext fun i => (hp i).2.antisymm (hp i).1
    simp [independentSubset, coin_zero, Law.pi_pure]
  have cube : (η ^ (1 / 3 : ℝ)) ^ 3 = η := by
    rw [← rpow_natCast, ← rpow_mul pos.le]
    norm_num
  have hs := rpow_pos_of_pos pos (1 / 3)
  generalize η ^ (1 / 3 : ℝ) = s at *
  let t := (exp s ^ 2)⁻¹
  have h0 : 0 < t := by positivity
  have h1 : t < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_lt_exp_iff.2 hs) two_ne_zero)
  have hβ : 1 + η * (1 / sinh s ^ 2) ≤ exp s :=
    calc 1 + η * (1 / sinh s ^ 2) ≤ 1 + η * (1 / s ^ 2) := by gcongr; exact self_le_sinh_iff.2 hs.le
      _ = s + 1 := by rw [← cube]; field_simp; ring
      _ ≤ exp s := add_one_le_exp s
  calc ((independentSubset p).ex fun R => μ (cylinder B R))
      = (unif (ι → Bool)).ex fun x => (independentSubset p).pr fun R => x ∈ cylinder B R := Law.ex_comm _ _ _
    _ ≤ (unif (ι → Bool)).ex fun x => exp s ^ k * explained t B x := by
        refine Law.ex_mono _ fun x => (pr_mem_cylinder_le hB h0 h1 hη hp x).trans ?_
        rw [inv_correlation_sq hs]
        exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
    _ ≤ exp s ^ k * (μ B / t ^ k) := by
        rw [Law.ex_const_mul]
        gcongr
        exact ex_explained_le hB h0 h1
    _ = exp (3 * k * s) * μ B := by
        rw [show (3 * k : ℝ) = (3 * k : ℕ) by simp, exp_nat_mul, inv_pow, div_inv_eq_mul]
        ring

/-- Escape is unlikely, because the zeros from which we can escape are the part of the cylinder outside the support. -/
theorem escapeProb_le {F : Type*} [Field F] {Q : MvPolynomial ι F} (hQ : IsSupport k (supp Q))
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : escapeProb Q η ≤ 3 * k * η ^ (1 / 3 : ℝ) := by
  set δ := 3 * k * η ^ (1 / 3 : ℝ)
  set grown := (randomSubset ι η).ex fun R => μ (cylinder (supp Q) R)
  have hδ : 0 ≤ δ := mul_nonneg (by positivity) (rpow_nonneg hη.1 _)
  have slow : exp (-δ) * grown ≤ μ (supp Q) := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos δ)]
    exact ex_μ_cylinder_le (p := fun _ => η) hQ hη fun _ => ⟨hη.1, le_rfl⟩
  calc escapeProb Q η = grown - μ (supp Q) := by
        simp only [escapeProb, μ_diff (subset_cylinder _ _), Law.ex_sub, Law.ex_const, grown]
    _ ≤ δ * grown := by
        have : 0 ≤ grown := Law.ex_nonneg _ _ fun _ => μ_nonneg _
        linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-δ)) this]
    _ ≤ δ := mul_le_of_le_one_right hδ (Law.ex_le_const _ fun _ => μ_le_one _)

end OrDegree
