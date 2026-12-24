import OrDegree.Statements
import OrDegree.AnyFunction
import OrDegree.Contrasts
import OrDegree.Sanity

/-! # The statements, proved -/

namespace OrDegree

open Real

theorem minimum_is_attained : MinimumIsAttained := fun F _ _ _ => pdeg_attained F

theorem lower_bound : LowerBound := fun F _ _ n ε => by
  simpa only [Fintype.card_fin] using le_pdeg_OR (ι := Fin n) F (ε := ε)

theorem lower_bound_for_any_distribution : LowerBoundForAnyDistribution := by
  intro F _ _ n d ε hn h3 Ω _ ν _ P degree zero other
  refine (lower_bound F n ε hn h3).trans (Nat.cast_le.2 (pdeg_le_of_measure F ν P degree fun x => ?_))
  cases value : OR (Fin n) x
  · simpa [OR_eq_false.1 value] using zero
  · obtain ⟨i, hi⟩ := OR_eq_true.1 value
    exact other _ (fun j => by cases h : x j <;> simp [cubePoint, h]) fun h => by simpa [cubePoint, hi] using congrFun h i

theorem upper_bound : UpperBound := fun F _ _ n ε hn h3 => by
  simpa only [Fintype.card_fin] using pdeg_OR_le (ι := Fin n) F (ε := ε) (by rwa [Fintype.card_fin]) (by linarith)

theorem classical_construction : ClassicalConstruction := fun F _ n => by
  simpa only [Fintype.card_fin] using pdeg_OR_le_logb (ι := Fin n) F

theorem logarithmic : Logarithmic := fun n hn =>
  ⟨by simpa only [Fintype.card_fin] using logb_le_pdeg_OR (ι := Fin n) ℝ (by simpa), classical_construction ℝ n hn⟩

theorem tight_at_every_error : TightAtEveryError := by
  refine ⟨1 / 3300, by norm_num, 10, fun F _ _ n ℓ two_le le_n => ?_⟩
  have hn : 1 / 2 ^ n ≤ (2 : ℝ) ^ (-ℓ) := by
    rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg le_n)
  have h3 : (2 : ℝ) ^ (-ℓ) ≤ 1 / 3 := (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg two_le)).trans (by numerical)
  have hℓ : logb 2 (1 / 2 ^ (-ℓ)) = ℓ := by
    rw [rpow_neg zero_le_two, one_div, inv_inv, logb_rpow two_pos (by norm_num)]
  have lower := lower_bound F n _ hn h3
  have upper := upper_bound F n _ hn h3
  simp only [hℓ] at lower upper
  exact ⟨by linarith, upper⟩

theorem least_degree_of_any_function : LeastDegreeOfAnyFunction := fun _ hδ =>
  (eventually_le_pdeg ℝ hδ).and (eventually_exists_pdeg_le ℝ hδ)

theorem growth_of_supports : GrowthOfSupports := fun _ _ _ _ _ _ degree _ hη _ hp =>
  ex_μ_cylinder_le (isSupport_supp degree) hη hp

theorem escape_is_unlikely : EscapeIsUnlikely := fun _ _ _ _ _ _ degree _ hη =>
  escapeProb_le (isSupport_supp degree) hη

theorem one_polynomial_at_many_scales : OnePolynomialAtManyScales := fun _ _ _ _ _ _ _ _ hκ low nonzero =>
  le_pr_scaleMixture (isSupport_supp le_rfl) nonzero hκ low

theorem exact_degree : ExactDegree := fun F _ n => (pdeg_zero_OR F).trans (Fintype.card_fin n)

theorem bounded_modulo_prime : BoundedModuloPrime := by
  intro p F _ _ prime n
  have := Fact.mk prime
  have half : (1 / p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (mod_cast prime.two_le)
  have third : (1 / p : ℝ) ^ 2 ≤ 1 / 3 := (pow_le_pow_left₀ (by positivity) half 2).trans (by norm_num)
  exact ⟨by simpa using pdeg_OR_le_of_charP (ι := Fin n) F p 1,
    (pdeg_anti (by positivity) third).trans (pdeg_OR_le_of_charP F p 2)⟩

theorem escape_modulo_prime : EscapeModuloPrime := fun p F _ _ prime _ hη =>
  have := Fact.mk prime
  tendsto_escapeProb_sum F p hη.1 hη.2

end OrDegree
