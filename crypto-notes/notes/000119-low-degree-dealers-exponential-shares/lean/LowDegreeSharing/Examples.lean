import LowDegreeSharing.Degree
import Shared.Probability.Fourier.Cube

/-!
# Examples
-/

namespace LowDegreeSharing

/-- Each product `r₁r₂` has bias `1/2`, and biases multiply. -/
theorem mass_sum_of_products (k : ℕ) :
    (law fun r : Fin k → ZMod 2 × ZMod 2 => ∑ i, (r i).1 * (r i).2).mass 1 = 1 / 2 - 1 / 2 ^ (k + 1) := by
  have one : ((unif (ZMod 2 × ZMod 2)).ex fun p => bitSign (p.1 * p.2)) = 1 / 2 := by
    simp [ex_unif_pair, ex_unif_F2]
  have bias := ex_unif_prod (ι := Fin k) fun _ (p : ZMod 2 × ZMod 2) => bitSign (p.1 * p.2)
  simp only [one, ← bitSign_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at bias
  simp only [bitSign_zmod, Law.ex_ite] at bias
  rw [Law.mass_def, pr_law, ← one_div_pow, pow_succ]
  linarith

theorem no_exact_short_seed : NoExactShortSeed := by
  rintro (_ | k) pos
  · omega
  refine ⟨mass_sum_of_products _, fun copy same => ?_⟩
  -- The number of seeds on which the copy is 1 would not be an integer.
  have mass := mass_sum_of_products (k + 1)
  rw [← same, Law.mass_def, pr_law, pr_unif'] at mass
  generalize Nat.card {u // copy u = 1} = count at mass
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at mass
  have odd : (2 * count + 1 : ℝ) = 2 * 2 ^ k := by
    rw [(div_eq_iff (by positivity)).1 mass]
    field_simp
    ring
  have : 2 * count + 1 = 2 * 2 ^ k := mod_cast odd
  omega

/-- The sign is its own derivative. -/
theorem sign_has_no_degree : SignHasNoDegree := by
  intro d
  induction d with
  | zero => exact fun h => absurd (degreeLE_zero_iff.1 h 1) (by decide)
  | succ d ih =>
    refine fun h => ih ?_
    convert degreeLE_succ_iff.1 h 1 using 1
    decide

theorem index_functions_exist : IndexFunctionsExist := fun k t =>
  ⟨Fin.cons (Fin (t ^ k) → Bool) fun _ => Fin t, _, .refl _, finFunctionFinEquiv, fun _ => rfl⟩

end LowDegreeSharing
