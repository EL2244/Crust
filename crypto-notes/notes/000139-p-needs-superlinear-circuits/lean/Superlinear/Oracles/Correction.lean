import Superlinear.SignedSums

/-! # Expanding a product of differences

Both the signed measure (Lemma 18.1) and compaction (Lemma 19.1) need a product in which some factors are differences
`f i - g i` and the others are `g i`. A signed sum gets it with two guessed bits for each factor. The *flag* `A i` says
that the factor is a difference, and the *mode* `B i` picks the term `f i`. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι : Type} [Fintype ι]

/-- The coefficient of the term with the flags `A` and the modes `B`. Each flag without its mode gives a factor of -1,
and a mode without its flag gives 0. -/
def correction (A B : ι → Bool) : ℝ := ∏ i, if A i = B i then 1 else if A i then -1 else 0

theorem abs_correction_le (A B : ι → Bool) : |correction A B| ≤ 1 := by
  rw [correction, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by split_ifs <;> simp

/-- In a term that counts, only flagged factors pick `f`. -/
theorem of_correction_ne_zero {A B : ι → Bool} (h : correction A B ≠ 0) (i : ι) (hi : B i) : A i := by
  by_contra no
  exact h (prod_eq_zero (mem_univ i) (by simp [hi, no]))

/-- Summing over the modes leaves a difference at each flagged factor. -/
theorem sum_correction [DecidableEq ι] (A : ι → Bool) (f g : ι → ℝ) :
    ∑ B, correction A B * ∏ i, (if B i then f i else g i) = ∏ i, if A i then f i - g i else g i := by
  simp only [correction, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (b : Bool) =>
    (if A i = b then 1 else if A i then -1 else 0) * if b then f i else g i]
  exact prod_congr rfl fun i _ => by cases A i <;> simp [sub_eq_add_neg]

/-- The coefficient costs a few gates for each factor. -/
theorem isSignedSum_correction :
    IsSignedSum (fun p : (ι → Bool) × (ι → Bool) => correction p.1 p.2) (Fintype.card ι * 7) := by
  refine IsSignedSum.prod (s := 5) univ fun i _ => ?_
  have allowed : HasCirc (fun p : (ι → Bool) × (ι → Bool) => p.2 i → p.1 i) 1 := by gates
  have negative : HasCirc (fun p : (ι → Bool) × (ι → Bool) => if p.1 i ∧ ¬p.2 i then (1 : F2) else 0) 2 := by
    gates
  exact ((IsSignedSum.test allowed).mul (.sign negative)).congr fun p => by
    cases h : p.1 i <;> cases h' : p.2 i <;> simp [h, h']

end Superlinear.Recursion
