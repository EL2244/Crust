import Mathlib

/-! # More about Mathlib's Hamming distance and Hamming weight -/

open Finset Function

variable {α ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-! ## Distance -/

theorem hammingDist_eq_sum (x y : ∀ i, β i) : hammingDist x y = ∑ i, if x i = y i then 0 else 1 := by
  simp only [hammingDist, card_filter, ne_eq, ite_not]

/-- Agreements and disagreements together make up all the positions. -/
theorem card_agree_add_hammingDist (x y : ∀ i, β i) : #{i | x i = y i} + hammingDist x y = Fintype.card ι :=
  card_filter_add_card_filter_not _

/-- Two words that agree outside `s` are at distance at most `#s`. -/
theorem hammingDist_le_card {x y : ∀ i, β i} {s : Finset ι} (h : ∀ i, i ∉ s → x i = y i) : hammingDist x y ≤ #s :=
  card_le_card fun i hi => Classical.byContradiction fun hs => (mem_filter.1 hi).2 (h i hs)

/-- Renaming the positions does not change the distance. -/
theorem hammingDist_comp_equiv {κ A : Type*} [Fintype κ] [DecidableEq A] (e : κ ≃ ι) (x y : ι → A) :
    hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  rw [hammingDist_eq_sum, hammingDist_eq_sum]
  exact e.sum_comp fun i => if x i = y i then 0 else 1

/-! ## Weight -/

section Zero

variable [∀ i, Zero (β i)]

theorem hammingNorm_eq_sum (x : ∀ i, β i) : hammingNorm x = ∑ i, if x i = 0 then 0 else 1 := hammingDist_eq_sum x 0

/-- Zero and nonzero entries together make up all the positions. -/
theorem card_zero_add_hammingNorm (x : ∀ i, β i) : #{i | x i = 0} + hammingNorm x = Fintype.card ι :=
  card_agree_add_hammingDist x 0

/-- A word that vanishes outside `s` has weight at most `#s`. -/
theorem hammingNorm_le_card {x : ∀ i, β i} {s : Finset ι} (h : ∀ i, i ∉ s → x i = 0) : hammingNorm x ≤ #s :=
  hammingDist_le_card (y := 0) h

/-- Renaming the positions does not change the weight. -/
theorem hammingNorm_comp_equiv {κ A : Type*} [Fintype κ] [DecidableEq A] [Zero A] (e : κ ≃ ι) (x : ι → A) :
    hammingNorm (x ∘ e) = hammingNorm x := hammingDist_comp_equiv e x 0

end Zero

theorem hammingNorm_smul_of_ne_zero {F : Type*} [Field F] [DecidableEq F] {a : F} (ha : a ≠ 0) (x : ι → F) :
    hammingNorm (a • x) = hammingNorm x := by
  simp [hammingNorm, ha]

section AddGroup

variable [∀ i, AddGroup (β i)]

theorem hammingDist_eq_hammingNorm_sub (x y : ∀ i, β i) : hammingDist x y = hammingNorm (x - y) := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

@[simp] theorem hammingNorm_neg (x : ∀ i, β i) : hammingNorm (-x) = hammingNorm x := by
  simp only [hammingNorm, Pi.neg_apply, ne_eq, neg_eq_zero]

theorem hammingNorm_sub_le (x y : ∀ i, β i) : hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y := by
  rw [← hammingDist_eq_hammingNorm_sub]; exact hammingDist_triangle_right x y 0

theorem hammingNorm_add_le (x y : ∀ i, β i) : hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  simpa only [sub_neg_eq_add, hammingNorm_neg] using hammingNorm_sub_le x (-y)

@[simp] theorem hammingDist_add_left (z x y : ∀ i, β i) : hammingDist (z + x) (z + y) = hammingDist x y := by
  simp only [hammingDist, Pi.add_apply, ne_eq, add_right_inj]

@[simp] theorem hammingDist_add_right (x y z : ∀ i, β i) : hammingDist (x + z) (y + z) = hammingDist x y := by
  simp only [hammingDist, Pi.add_apply, ne_eq, add_left_inj]

end AddGroup
