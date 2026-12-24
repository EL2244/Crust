import Mathlib

/-! # Numbers with `j` digits in base `q` -/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {q j : ℕ}

/-- The number with the digits `D` in base `q`. This extends `finFunctionFinEquiv` to digits that may be `q` or more. -/
def ofDigits (q : ℕ) (D : Fin j → ℕ) : ℕ := ∑ d : Fin j, D d * q ^ (d : ℕ)

theorem ofDigits_add (D D' : Fin j → ℕ) : ofDigits q (fun d => D d + D' d) = ofDigits q D + ofDigits q D' := by
  simp only [ofDigits, add_mul, sum_add_distrib]

theorem ofDigits_lt {D : Fin j → ℕ} (h : ∀ d, D d < q) : ofDigits q D < q ^ j :=
  (finFunctionFinEquiv fun d => ⟨D d, h d⟩).isLt

theorem ofDigits_top (hq : 1 ≤ q) : (ofDigits q fun _ : Fin j => q - 1) + 1 = q ^ j := by
  simpa only [ofDigits, mul_comm (q - 1), Nat.sub_add_cancel hq, sum_range, sum_mul] using geom_sum_mul_add (q - 1) j

theorem ofDigits_injective {D D' : Fin j → ℕ} (h : ∀ d, D d < q) (h' : ∀ d, D' d < q)
    (e : ofDigits q D = ofDigits q D') : D = D' := by
  simpa [funext_iff] using
    finFunctionFinEquiv.injective (a₁ := fun d => ⟨D d, h d⟩) (a₂ := fun d => ⟨D' d, h' d⟩) (Fin.ext e)

/-- The digit sum of a multiple of `q - 1` below `q ^ j - 1` falls short of the largest by at least `q - 1`. -/
theorem exists_small_digits (hq : 1 ≤ q) {l : ℕ} (hl : l < q ^ j - 1) (hdvd : q - 1 ∣ l) :
    ∃ D : Fin j → ℕ, l = ofDigits q D ∧ ∑ d, D d + (q - 1) ≤ j * (q - 1) := by
  obtain ⟨D, le, rfl⟩ : ∃ D : Fin j → ℕ, D ≤ (fun _ => q - 1) ∧ ofDigits q D = l :=
    let ⟨D, hD⟩ := finFunctionFinEquiv.surjective (⟨l, by omega⟩ : Fin (q ^ j))
    ⟨fun d => D d, fun d => Nat.le_sub_one_of_lt (D d).isLt, congrArg Fin.val hD⟩
  have congruent : ofDigits q D ≡ ∑ d, D d [MOD q - 1] :=
    .sum fun d _ => by simpa using ((Nat.modEq_sub hq).pow d).mul_left (D d)
  have short : ∑ d, D d < j * (q - 1) := by
    have top := ofDigits_top (j := j) hq
    simpa using Fintype.sum_strictMono (le.lt_of_ne (by rintro rfl; omega))
  have multiple := congruent.symm.trans hdvd.modEq_zero_nat
  exact ⟨D, rfl, (multiple.trans (dvd_mul_left _ j).zero_modEq_nat).add_le_of_lt short⟩

theorem pow_ofDigits {R : Type} [CommMonoid R] (x : R) (D : Fin j → ℕ) :
    x ^ ofDigits q D = ∏ d : Fin j, (x ^ q ^ (d : ℕ)) ^ D d := by
  simp only [ofDigits, ← pow_mul', prod_pow_eq_pow_sum]

end RandomizedEncodings.PowerFilter
