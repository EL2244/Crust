import MaskedHiding.BadRuns
/-! The test x^(2^64) = x decides membership in the subfield of 2^64 elements. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inL_iff [Finite K] (L : Subfield K) (hL : Nat.card L = 2 ^ 64) (x : K) : InL x ↔ x ∈ L := by
  have a : ∀ y ∈ L, InL y := fun y hy => inL_of_sub L.subtype hL (j := 1) rfl ⟨y, hy⟩
  refine ⟨fun h => ?_, a x⟩
  have b := Pr_fix (K := K) (n := 2 ^ 64) (by norm_num)
  rw [Pr_card, div_eq_mul_inv, mul_le_mul_iff_left₀ (inv_pos.mpr (by exact_mod_cast Nat.card_pos)), ← hL] at b
  have c : (L : Set K) = {y | InL y} := Set.eq_of_subset_of_ncard_le a (by
    unfold InL; rw [← hL]; exact_mod_cast b)
  exact c.ge h
end MaskedHiding
