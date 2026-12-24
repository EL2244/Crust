import Superlinear.Gates.Numbers

/-! # Ranks, and numbering the items with equal keys (Section 17.2)

To *number* the items of a list by a key is to tell each item how many earlier items have the same key. The items with
one key then have the numbers 0, 1, 2, ..., each once. So a number can serve as a place in a bin, and its residue
spreads the items evenly over a set of routes. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι K : Type}

/-- Numbers with two digits in base `n` are compared by the high digit first. -/
theorem two_digits_lt {a a' b b' n : ℕ} (h : b < n) (h' : b' < n) :
    a * n + b < a' * n + b' ↔ a < a' ∨ a = a' ∧ b < b' := by
  have gap {x y : ℕ} (lt : x < y) : x * n + n ≤ y * n := Nat.succ_mul x n ▸ Nat.mul_le_mul_right n lt
  rcases lt_trichotomy a a' with lt | rfl | gt
  · have := gap lt; omega
  · omega
  · have := gap gt; omega

/-! ## Ranks -/

/-- The number of elements of `S` that come before `i`, when they are ordered by `pos`. -/
def rankIn (S : Finset ι) (pos : ι → ℕ) (i : ι) : ℕ := (S.filter fun j => pos j < pos i).card

section
variable {S : Finset ι} {pos : ι → ℕ} {i j : ι}

theorem rankIn_lt_card (hi : i ∈ S) : rankIn S pos i < S.card :=
  card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl _⟩)

/-- The ranks are in the same order as the elements. -/
theorem rankIn_lt_rankIn (hi : i ∈ S) : rankIn S pos i < rankIn S pos j ↔ pos i < pos j := by
  have mono {a b : ι} (le : pos a ≤ pos b) : (S.filter fun k => pos k < pos a) ⊆ S.filter fun k => pos k < pos b :=
    monotone_filter_right S fun _ _ lt => lt.trans_le le
  refine ⟨fun h => Nat.lt_of_not_le fun le => Nat.not_le.2 h (card_le_card (mono le)), fun h => card_lt_card ?_⟩
  exact (ssubset_iff_of_subset (mono h.le)).2 ⟨i, mem_filter.2 ⟨hi, h⟩, by simp⟩

theorem rankIn_injective (distinct : Function.Injective pos) (hi : i ∈ S) (hj : j ∈ S)
    (same : rankIn S pos i = rankIn S pos j) : i = j := by
  have := rankIn_lt_rankIn (pos := pos) (j := j) hi
  have := rankIn_lt_rankIn (pos := pos) (j := i) hj
  exact distinct (by omega)

/-- The ranks are the numbers below the size of the set, each once. -/
theorem sum_rankIn (distinct : Function.Injective pos) (f : ℕ → ℕ) :
    ∑ i ∈ S, f (rankIn S pos i) = ∑ n ∈ range S.card, f n := by
  have injective : Set.InjOn (rankIn S pos) S := fun _ hi _ hj => rankIn_injective distinct hi hj
  have all : S.image (rankIn S pos) = range S.card :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun i hi => mem_range.2 (rankIn_lt_card hi))
      (by rw [card_image_of_injOn injective, card_range])
  rw [← sum_image injective, all]

end

/-! ## Numbering -/

variable [Fintype ι] [DecidableEq K]

/-- Some fixed order of the locations `ι`, for when it does not matter which. -/
def placeOf (i : ι) : ℕ := Fintype.equivFin ι i

theorem placeOf_injective : Function.Injective (placeOf : ι → ℕ) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

theorem placeOf_lt (i : ι) : placeOf i < Fintype.card ι := (Fintype.equivFin ι i).2

/-- **The multiprefix count:** the number of items before `i`, in the order `pos`, that have the same key as `i`. -/
def numberOf (pos : ι → ℕ) (key : ι → K) (i : ι) : ℕ := rankIn (univ.filter fun j => key j = key i) pos i

theorem numberOf_lt (pos : ι → ℕ) (key : ι → K) (i : ι) : numberOf pos key i < Fintype.card ι :=
  (rankIn_lt_card (by simp)).trans_le (card_le_univ _)

/-- Its key and its number determine an item. -/
theorem numberOf_injective {key : ι → K} {i j : ι} (sameKey : key i = key j)
    (sameNumber : numberOf placeOf key i = numberOf placeOf key j) : i = j := by
  simp only [numberOf, sameKey] at sameNumber
  exact rankIn_injective placeOf_injective (by simp [sameKey]) (by simp) sameNumber

/-- The items with the key `k` have the numbers 0, 1, 2, ..., each once. -/
theorem sum_numberOf (key : ι → K) (k : K) (f : ℕ → ℕ) :
    ∑ i, (if key i = k then f (numberOf placeOf key i) else 0) =
      ∑ n ∈ range (univ.filter fun i => key i = k).card, f n := by
  rw [← sum_rankIn placeOf_injective, ← sum_filter]
  exact sum_congr rfl fun i hi => by rw [numberOf, (mem_filter.1 hi).2]

/-! ## Residues -/

/-- The number `k` modulo the size of `R`: its lowest bits, read as an element of `R`. -/
def residueIn (R : Type) [Strings R] (k : ℕ) : R := recode R (bin (len R) k)

/-- **The residue bound.** At most `m / |R| + 1` of the numbers below `m` have a given residue. -/
theorem residue_bound {R : Type} [Strings R] [Fintype R] [DecidableEq R] (r : R) (m : ℕ) :
    Fintype.card R * ∑ k ∈ range m, (if residueIn R k = r then 1 else 0) ≤ m + Fintype.card R := by
  have congruent : m.count (residueIn R · = r) ≤ m.count (· ≡ num (recode (Word (len R)) r) [MOD 2 ^ len R]) :=
    Nat.count_mono_left fun k _ same => by
      rw [← same, residueIn, recode_recode (by simp), num_bin_eq_mod, Nat.ModEq, Nat.mod_mod]
  rw [Nat.count_modEq_card _ (Nat.two_pow_pos _), Nat.count_eq_card_filter_range, card_filter] at congruent
  grw [card_strings, congruent, ite_le_one le_rfl (Nat.zero_le 1), mul_add_one, Nat.mul_div_le]

end Superlinear.Recursion
