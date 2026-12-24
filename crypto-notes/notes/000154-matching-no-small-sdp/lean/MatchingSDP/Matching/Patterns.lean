import MatchingSDP.Definitions

/-!
# Moving between patterns, two points at a time (Lemma 5.8, Step 2)

Two subsets of `N` with the same parity are joined by a path of at most `|N| + 2` steps, each of which adds or removes
two points. -/

namespace MatchingSDP

open Finset

variable {N : Type} [Fintype N] [DecidableEq N] {τ : ZMod 2}

/-- The paper's `Y_u`: the subsets of parity `τ`. -/
def patterns (N : Type) [Fintype N] (τ : ZMod 2) : Finset (Finset N) := {y | (#y : ZMod 2) = τ}

omit [DecidableEq N] in
theorem mem_patterns {y : Finset N} : y ∈ patterns N τ ↔ (#y : ZMod 2) = τ := by simp [patterns]

omit [DecidableEq N] in
theorem patterns_nonempty [Nonempty N] (τ : ZMod 2) : (patterns N τ).Nonempty := by
  obtain rfl | rfl : τ = 0 ∨ τ = 1 := by revert τ; decide
  exacts [⟨∅, mem_patterns.2 rfl⟩, ⟨{Classical.arbitrary N}, mem_patterns.2 rfl⟩]

/-- At most `2 ^ (|N| - 1)` patterns: given a pattern's points other than a fixed `i`, the parity determines whether it contains `i`. -/
theorem card_patterns_le [Nonempty N] : #(patterns N τ) ≤ 2 ^ (Fintype.card N - 1) := by
  obtain ⟨i⟩ := ‹Nonempty N›
  rw [← card_univ, ← card_erase_of_mem (mem_univ i), ← card_powerset]
  have mem {y y' : Finset N} (hy : y ∈ patterns N τ) (hy' : y' ∈ patterns N τ) (same : y.erase i = y'.erase i)
      (hi : i ∈ y) : i ∈ y' := by
    by_contra hi'
    rw [mem_patterns, ← card_erase_add_one hi, same, erase_eq_of_notMem hi', ← mem_patterns.1 hy'] at hy
    simp at hy
  refine card_le_card_of_injOn (·.erase i) (fun y _ => mem_powerset.2 (erase_subset_erase i (subset_univ y)))
    fun y hy y' hy' same => Finset.ext fun j => ?_
  by_cases hj : j = i
  · exact hj ▸ ⟨mem hy hy' same, mem hy' hy same.symm⟩
  · simpa [hj] using Finset.ext_iff.1 same j

/-- `y'` is `y` with two more points. -/
def AddsPair (y y' : Finset N) : Prop := ∃ i j, i ≠ j ∧ i ∉ y ∧ j ∉ y ∧ y' = insert i (insert j y)

omit [Fintype N] in
theorem AddsPair.card {y y' : Finset N} (h : AddsPair y y') : #y' = #y + 2 := by
  obtain ⟨i, j, ne, hi, hj, rfl⟩ := h
  simp [ne, hi, hj]

theorem AddsPair.mem_patterns_iff {y y' : Finset N} (h : AddsPair y y') : y' ∈ patterns N τ ↔ y ∈ patterns N τ := by
  rw [mem_patterns, mem_patterns, h.card, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- If adding two points moves a pattern by at most `δ`, then any two patterns are within `(|N| + 2) δ`. -/
theorem dist_patterns_le (three : 3 ≤ Fintype.card N) {dist : Finset N → Finset N → ℝ} {δ : ℝ} (δ₀ : 0 ≤ δ)
    (refl : ∀ y, dist y y = 0) (symm : ∀ y y', dist y y' = dist y' y)
    (triangle : ∀ y y' y'', dist y y'' ≤ dist y y' + dist y' y'')
    (step : ∀ y ∈ patterns N τ, ∀ y', AddsPair y y' → dist y' y ≤ δ)
    {y y' : Finset N} (hy : y ∈ patterns N τ) (hy' : y' ∈ patterns N τ) : dist y y' ≤ (Fintype.card N + 2) * δ := by
  -- Remove pairs until at most one point is left.
  have descend (y : Finset N) : y ∈ patterns N τ → ∃ y₀ ∈ patterns N τ, #y₀ ≤ 1 ∧ 2 * dist y y₀ ≤ #y * δ := by
    induction y using Finset.strongInduction with | H y ih =>
    intro hy
    rcases le_or_gt #y 1 with small | large
    · exact ⟨y, hy, small, by rw [refl, mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) δ₀⟩
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 large
    have adds : AddsPair ((y.erase i).erase j) y := ⟨i, j, ne, by simp, by simp, by ext; grind⟩
    have rest := adds.mem_patterns_iff.1 hy
    obtain ⟨y₀, hy₀, small, close⟩ := ih _ ((erase_subset ..).trans_ssubset (erase_ssubset hi)) rest
    refine ⟨y₀, hy₀, small, ?_⟩
    rw [adds.card]
    push_cast
    linarith [triangle y ((y.erase i).erase j) y₀, step _ rest y adds]
  -- Two single points are both one step from a set of three.
  have bottom {a b : Finset N} (ha : a ∈ patterns N τ) (hb : b ∈ patterns N τ) (a₁ : #a ≤ 1) (b₁ : #b ≤ 1) :
      dist a b ≤ 2 * δ := by
    rcases eq_or_ne a b with rfl | ne
    · linarith [refl a]
    have parity : #a % 2 = #b % 2 :=
      (ZMod.natCast_eq_natCast_iff' ..).1 ((mem_patterns.1 ha).trans (mem_patterns.1 hb).symm)
    have : ¬(#a = 0 ∧ #b = 0) := fun h => ne ((card_eq_zero.1 h.1).trans (card_eq_zero.1 h.2).symm)
    obtain ⟨i, rfl⟩ := card_eq_one.1 (show #a = 1 by omega)
    obtain ⟨j, rfl⟩ := card_eq_one.1 (show #b = 1 by omega)
    obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ) (card_le_two.trans_lt three)
    have ij : i ≠ j := by simpa using ne
    have left := step {i} ha {j, l, i} ⟨j, l, by grind, by grind, by grind, rfl⟩
    have right := step {j} hb {j, l, i} ⟨i, l, by grind, by grind, by grind, by ext; grind⟩
    linarith [triangle {i} {j, l, i} {j}, symm {i} {j, l, i}]
  obtain ⟨a, ha, a₁, ya⟩ := descend y hy
  obtain ⟨b, hb, b₁, yb⟩ := descend y' hy'
  have size (y : Finset N) : #y * δ ≤ Fintype.card N * δ := mul_le_mul_of_nonneg_right (mod_cast card_le_univ y) δ₀
  linarith [triangle y a y', triangle a b y', symm b y', bottom ha hb a₁ b₁, size y, size y']

end MatchingSDP
