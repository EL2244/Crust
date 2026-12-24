import Shared.Complexity.Bits.Degree

/-! Möbius inversion gives the coefficients of a function on a cube. -/

noncomputable section

namespace Complexity

open Finset

variable {ι : Type} {f : (ι → F2) → F2} {S : Finset ι} {d : ℕ}

variable [DecidableEq ι]

/-- The coefficient of the monomial supported on `S`, namely the sum of the values of `f` at all subsets of `S`. -/
def monomCoeff (f : (ι → F2) → F2) (S : Finset ι) : F2 := ∑ T ∈ S.powerset, f fun i => if i ∈ T then 1 else 0

@[simp] theorem monomCoeff_empty : monomCoeff f ∅ = f 0 := by
  simp [monomCoeff, Pi.zero_def]

/-- If the function does not depend on a variable, every monomial containing that variable has coefficient zero. -/
theorem monomCoeff_eq_zero {i : ι} (hi : i ∈ S) (free : ∀ x y, (∀ j ≠ i, x j = y j) → f x = f y) :
    monomCoeff f S = 0 := by
  rw [monomCoeff, ← insert_erase hi, sum_powerset_insert (notMem_erase i S), ← sum_add_distrib]
  refine sum_eq_zero fun T _ => ?_
  rw [free _ (fun j => if j ∈ insert i T then 1 else 0) fun j hj => by simp [hj], CharTwo.add_self_eq_zero]

theorem monomCoeff_monom (U : Finset ι) : monomCoeff (monom U) S = if U = S then 1 else 0 := by
  by_cases sub : S ⊆ U
  · have value (T : Finset ι) (hT : T ∈ S.powerset) :
        (monom U fun i => if i ∈ T then 1 else 0) = if U = T then 1 else 0 :=
      (F2.prod_eq_ite _ _ ⟨fun e i hi => ite_eq_left (e ▸ hi), fun all =>
        Subset.antisymm (fun i hi => by simpa using all i hi) ((mem_powerset.1 hT).trans sub)⟩).symm
    rw [monomCoeff, sum_congr rfl value, sum_ite_eq]
    exact if_congr ⟨fun h => (mem_powerset.1 h).antisymm sub, fun e => e ▸ mem_powerset_self U⟩ rfl rfl
  · obtain ⟨i, hS, hU⟩ := not_subset.1 sub
    rw [ite_eq_right fun e : U = S => hU (e ▸ hS)]
    exact monomCoeff_eq_zero hS fun x y e => prod_congr rfl fun j hj => e j fun ji => hU (ji ▸ hj)

variable [Fintype ι]

/-- Uniqueness of the coefficients. -/
theorem monomCoeff_eq {c : Finset ι → F2} (h : ∀ x, f x = ∑ U, c U * monom U x) : monomCoeff f S = c S := by
  have e : monomCoeff f S = ∑ U, c U * monomCoeff (monom U) S := by
    simp only [monomCoeff, h, mul_sum]
    exact sum_comm
  simp [e, monomCoeff_monom]

theorem eq_sum_monomCoeff (f : (ι → F2) → F2) (x : ι → F2) : f x = ∑ S, monomCoeff f S * monom S x := by
  obtain ⟨c, h⟩ := exists_eq_sum_monom f
  simp only [monomCoeff_eq h, h x]

theorem DegLE.monomCoeff_eq_zero (h : DegLE f d) (hS : d < #S) : monomCoeff f S = 0 := by
  obtain ⟨c, high, e⟩ := h.exists_coeff
  rw [monomCoeff_eq e, high S hS]

/-- If a function has degree at most `d` and is zero at every point of weight at most `d`, it is zero everywhere. -/
theorem DegLE.eq_zero_of_low_weight (hf : DegLE f d)
    (zero : ∀ S : Finset ι, #S ≤ d → f (fun i => if i ∈ S then 1 else 0) = 0) : f = 0 := by
  have coeff (S : Finset ι) : monomCoeff f S = 0 := (lt_or_ge d #S).elim hf.monomCoeff_eq_zero fun le =>
    Finset.sum_eq_zero fun T hT => zero T ((card_le_card (mem_powerset.1 hT)).trans le)
  exact funext fun x => by simp [eq_sum_monomCoeff f x, coeff]

end Complexity
