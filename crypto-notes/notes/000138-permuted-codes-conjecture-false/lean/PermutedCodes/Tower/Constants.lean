import PermutedCodes.Tower.Level
import Shared.Algebra.Fields.Basic
import Shared.Algebra.Polynomial.Roots

/-!
# The field with `ℓ ^ 2` elements

Raising to the power `ℓ` is additive, and the trace `a ^ ℓ + a` vanishes at exactly `ℓ` elements.
-/

namespace PermutedCodes.Tower.IsSquareField

open Finset Polynomial

theorem eight_le {K : Type} [Fintype K] {ℓ : ℕ} (hK : IsSquareField K ℓ) : 8 ≤ ℓ := by
  obtain ⟨e, he, rfl⟩ := hK.pow
  exact Nat.pow_le_pow_right two_pos he

theorem two_le {K : Type} [Fintype K] {ℓ : ℕ} (hK : IsSquareField K ℓ) : 2 ≤ ℓ := le_trans (by norm_num) hK.eight_le

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {ℓ : ℕ} (hK : IsSquareField K ℓ)
include hK

theorem charP : CharP K 2 := by
  obtain ⟨e, -, rfl⟩ := hK.pow
  exact charP_of_card_eq_prime_pow (hK.card.trans (pow_mul 2 e 2).symm)

variable (F) in
/-- Every field that contains `K` has characteristic two. -/
theorem charP_extension : CharP F 2 := (Algebra.charP_iff K F 2).1 hK.charP

theorem add_pow (x y : F) : (x + y) ^ ℓ = x ^ ℓ + y ^ ℓ := by
  have := hK.charP_extension F
  obtain ⟨e, -, rfl⟩ := hK.pow
  exact add_pow_char_pow ..

/-- The subfield with `ℓ` elements is the kernel of the trace `a ^ ℓ + a`. The trace takes no value more than `ℓ` times, and
it maps all `ℓ ^ 2` elements into its kernel. -/
theorem card_kernel [DecidableEq K] : #{a : K | a ^ ℓ + a = 0} = ℓ := by
  have := hK.charP
  have two := hK.two_le
  have fiber (b : K) : #{a : K | a ^ ℓ + a = b} ≤ ℓ := by
    have degree : (X ^ ℓ + (X - C b) : K[X]).natDegree = ℓ := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp; omega
    have := card_filter_eval_eq_zero_le (ne_zero_of_natDegree_gt (n := 1) (degree.symm ▸ two)) univ
    rw [degree] at this
    simpa [← add_sub_assoc, sub_eq_zero] using this
  have into (a : K) : (a ^ ℓ + a) ^ ℓ + (a ^ ℓ + a) = 0 := by
    rw [hK.add_pow, ← pow_mul, ← sq, ← hK.card, FiniteField.pow_card, add_comm a, CharTwo.add_self_eq_zero]
  have count := card_le_mul_card_image_of_maps_to (s := univ) (t := {a : K | a ^ ℓ + a = 0}) (f := fun a : K => a ^ ℓ + a)
    (fun a _ => mem_filter.2 ⟨mem_univ _, into a⟩) ℓ fun b _ => fiber b
  rw [card_univ, hK.card, sq] at count
  exact (fiber 0).antisymm (Nat.le_of_mul_le_mul_left count (by omega))

end PermutedCodes.Tower.IsSquareField
