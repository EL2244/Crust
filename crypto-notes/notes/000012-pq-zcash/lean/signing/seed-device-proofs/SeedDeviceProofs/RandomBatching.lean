import SeedDeviceProofs.SharedTools
/-! Random-coefficient batching.
err i is the error of claim i, fixed before the coefficients; c is any term fixed before them. -/
open Finset Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep
variable {F : Type} [Field F] [Fintype F] {ι : Type} [Fintype ι]

/-- Powers of one challenge with distinct exponents in [1, n]: error n/|F|. -/
theorem batch_powers (err : ι → F) (c : F) (ex : ι → ℕ) (hinj : Function.Injective ex) (n : ℕ)
    (hex : ∀ i, 1 ≤ ex i ∧ ex i ≤ n) (h : ∃ i, err i ≠ 0) :
    #{g : F | c + ∑ i, g ^ ex i * err i = 0} ≤ n := by
  obtain ⟨i, hi⟩ := h
  let p : F[X] := C c + ∑ i, monomial (ex i) (err i)
  have hp : p ≠ 0 := by
    intro e
    have : p.coeff (ex i) = err i := by
      have h1 := (hex i).1
      simp only [p, coeff_add, finset_sum_coeff, coeff_monomial, coeff_C]
      rw [if_neg (by omega), sum_eq_single i (fun j _ hj => if_neg (hinj.ne hj)) (by simp)]
      simp
    rw [e] at this; exact hi (by simpa using this.symm)
  have hd : p.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (hex j).2
  refine le_trans (le_of_eq ?_) ((roots_le p hp).trans hd)
  congr 1; ext g
  simp [p, eval_finset_sum, mul_comm]

end WitnessUpkeep
