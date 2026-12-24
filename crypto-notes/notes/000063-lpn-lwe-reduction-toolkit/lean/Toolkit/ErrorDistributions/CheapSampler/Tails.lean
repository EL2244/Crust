import Toolkit.ErrorDistributions.CheapSampler.Tables
/-! The standard deviation of the Gaussian in the numerical case, and the probability of its tails, by computation. -/
namespace Toolkit.GaussianTails
open Law Finset CheapSampler

/-- Rational bounds on a mean under the Gaussian. -/
theorem mean_between (F : ℤ → ℚ) (lo hi : ℚ)
    (numbers : let mean := ∑ x ∈ Icc (-47) 47, gaussianTable 46 x * F x; lo ≤ mean ∧ mean ≤ hi) :
    lo ≤ ((gaussian 46).ex fun x => F x) ∧ ((gaussian 46).ex fun x => F x) ≤ hi := by
  rw [(gaussian_tabulates 46 le_rfl).ex_eq]
  exact ⟨Rat.cast_le.2 numbers.1, Rat.cast_le.2 numbers.2⟩

theorem standard_deviation : |√((gaussian 46).ex fun x => (x : ℝ) ^ 2) - 3.2| ≤ 0.005 := by
  obtain ⟨lo, hi⟩ := mean_between (fun x => x ^ 2) (1024 / 100) (1025 / 100) (by decide +kernel)
  push_cast at lo hi
  generalize (gaussian 46).ex _ = variance at lo hi
  have above : 3.2 ≤ √variance := Real.le_sqrt_of_sq_le (by linarith)
  have below : √variance ≤ 3.205 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- About one error in 44,000 lies beyond the cut. -/
theorem one_error : let inside := (gaussian 46).pr fun x => ¬ 13 < |x|
    (1 - 1 / 43500 : ℚ) ≤ inside ∧ inside ≤ (1 - 1 / 43700 : ℚ) := by
  have indicator : ((gaussian 46).pr fun x => ¬ 13 < |x|)
      = (gaussian 46).ex fun x => ((if 13 < |x| then 0 else 1 : ℚ) : ℝ) :=
    ex_congr _ fun x => by by_cases far : 13 < |x| <;> simp only [far] <;> simp
  rw [indicator]
  exact mean_between _ _ _ (by decide +kernel)

/-- So 2048 errors contain one that large with probability 4.6%. -/
theorem some_error : |(((gaussian 46).iid (Fin 2048)).pr fun e => ∃ i, 13 < |e i|) - 0.046| ≤ 0.0005 := by
  have numbers : (9535 / 10000 : ℚ) ≤ (1 - 1 / 43500) ^ 2048 ∧ (1 - 1 / 43700) ^ 2048 ≤ (9545 / 10000 : ℚ) := by
    decide +kernel
  generalize 2048 = m at numbers ⊢
  have complement (e : Fin m → ℤ) : (∃ i, 13 < |e i|) ↔ ¬ ∀ i, ¬ 13 < |e i| := not_forall_not.symm
  rw [pr_congr _ complement, pr_not, pr_iid_forall _ fun x : ℤ => ¬ 13 < |x|, Fintype.card_fin]
  simp only [← Rat.cast_le (K := ℝ), Rat.cast_pow] at numbers
  have lo := numbers.1.trans (pow_le_pow_left₀ (by norm_num) one_error.1 m)
  have hi := (pow_le_pow_left₀ (pr_nonneg _ _) one_error.2 m).trans numbers.2
  push_cast at lo hi
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Toolkit.GaussianTails
