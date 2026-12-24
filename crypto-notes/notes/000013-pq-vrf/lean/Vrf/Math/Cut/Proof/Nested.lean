import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Nested farthest cuts

For a submodular count δ of sets, the sets `A j` start from a root, take in all out-neighbours at each step and then move
to the farthest set that costs no more. -/
namespace Vrf.Math.Cut
open Finset
variable {W : Type} [Fintype W] [DecidableEq W]

/-- A maximal minimiser of δ among the sets that contain B. -/
theorem farthest (δ : Finset W → ℕ) (B : Finset W) :
    ∃ A, B ⊆ A ∧ δ A ≤ δ B ∧ ∀ C, A ⊂ C → δ A < δ C := by
  obtain ⟨M, hM, hmin⟩ := exists_min_image (univ.filter (B ⊆ ·)) δ ⟨B, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hM hmin
  obtain ⟨A, hA, hmax⟩ := exists_max_image (univ.filter fun C => B ⊆ C ∧ δ C = δ M) card ⟨M, by simp [hM]⟩
  simp only [mem_filter, mem_univ, true_and] at hA hmax
  refine ⟨A, hA.1, hA.2 ▸ hmin B Subset.rfl, fun C hC => ?_⟩
  have hB : B ⊆ C := hA.1.trans hC.subset
  rcases (hmin C hB).lt_or_eq with h | h
  · exact hA.2 ▸ h
  · exact absurd (hmax C ⟨hB, h.symm⟩) (not_le.2 (card_lt_card hC))

theorem nested (δ : Finset W → ℕ) (sub : ∀ A B, δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B)
    (g : Finset W → Finset W) (hg : ∀ A, A ⊆ g A) (h2 : ∀ A, δ (g A) ≤ 2 * δ A)
    (R : Finset W) (hR : δ R ≤ 1) (pos : ∀ B, R ⊆ B → 1 ≤ δ B) (j : ℕ) :
    ∃ A, R ⊆ A ∧ δ A ≤ 2 ^ j ∧ (∀ C, A ⊂ C → δ A < δ C) ∧
      ∀ X, R ⊆ X → (∀ B, R ⊆ B → X ∩ g B ⊆ B → X ⊆ B) → X ⊆ A ∨ δ (X ∪ A) + j + 1 ≤ δ A + δ X := by
  induction j with
  | zero =>
    obtain ⟨A, h1, h2, h3⟩ := farthest δ R
    refine ⟨A, h1, by simpa using h2.trans hR, h3, fun X hX _ => Or.inr ?_⟩
    have := sub X A
    have := pos (X ∩ A) (subset_inter hX h1)
    omega
  | succ j ih =>
    obtain ⟨A, hRA, hA, far, hX⟩ := ih
    obtain ⟨A', h1, h2', h3⟩ := farthest δ (g A)
    have hAA : A ⊆ A' := (hg A).trans h1
    refine ⟨A', hRA.trans hAA, ?_, h3, fun X hRX reach => ?_⟩
    · have := h2 A
      rw [pow_succ]; omega
    by_cases hin : X ⊆ A
    · exact Or.inl (hin.trans hAA)
    refine Or.inr ?_
    have e := (hX X hRX reach).resolve_left hin
    have hY : A ⊂ (X ∪ A) ∩ A' := by
      refine ⟨subset_inter subset_union_right hAA, fun h => hin (reach A hRA fun x hx => h ?_)⟩
      rw [mem_inter] at hx ⊢
      exact ⟨mem_union_left _ hx.1, h1 hx.2⟩
    have := far _ hY
    have s := sub (X ∪ A) A'
    rw [union_assoc, union_eq_right.2 hAA] at s
    omega

/-- Every set X that costs at most j + 1 and is reachable from the root within itself lies in one set of cost `2 ^ j`. -/
theorem covers (δ : Finset W → ℕ) (sub : ∀ A B, δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B)
    (g : Finset W → Finset W) (hg : ∀ A, A ⊆ g A) (h2 : ∀ A, δ (g A) ≤ 2 * δ A)
    (R : Finset W) (hR : δ R ≤ 1) (pos : ∀ B, R ⊆ B → 1 ≤ δ B) (j : ℕ) :
    ∃ A, δ A ≤ 2 ^ j ∧ ∀ X, R ⊆ X → (∀ B, R ⊆ B → X ∩ g B ⊆ B → X ⊆ B) → δ X ≤ j + 1 → X ⊆ A := by
  obtain ⟨A, -, hA, far, hX⟩ := nested δ sub g hg h2 R hR pos j
  refine ⟨A, hA, fun X h1 h2 h3 => by_contra fun hin => ?_⟩
  have e := (hX X h1 h2).resolve_left hin
  have := far (X ∪ A) ⟨subset_union_right, fun h => hin (subset_union_left.trans h)⟩
  omega

/-- The edges that leave A, in a network where x has the edges `out x` and `s x` edges to a sink. -/
def leave (out : W → Finset W) (s : W → ℕ) (A : Finset W) : ℕ := ∑ x ∈ A, (s x + (out x \ A).card)
/-- A with its out-neighbours. -/
def grow (out : W → Finset W) (A : Finset W) : Finset W := A ∪ A.biUnion out
variable (out : W → Finset W) (s : W → ℕ)

theorem leave_eq (A : Finset W) :
    leave out s A = ∑ x, if x ∈ A then s x + ∑ y ∈ out x, if y ∈ A then 0 else 1 else 0 := by
  rw [leave, ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun x _ => ?_
  rw [sdiff_eq_filter, card_filter]
  simp only [ite_not]

theorem leave_sub (A B : Finset W) : leave out s (A ∪ B) + leave out s (A ∩ B) ≤ leave out s A + leave out s B := by
  simp only [leave_eq, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp only [mem_union, mem_inter, a, b, or_self, and_self, if_true,
    if_false, or_false, false_or, and_false, false_and, add_zero, zero_add, le_refl, add_le_add_iff_left]
  · have : (∑ y ∈ out x, if y ∈ A ∨ y ∈ B then 0 else 1) + (∑ y ∈ out x, if y ∈ A ∧ y ∈ B then 0 else 1) ≤
        (∑ y ∈ out x, if y ∈ A then 0 else 1) + (∑ y ∈ out x, if y ∈ B then 0 else 1) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by by_cases y ∈ A <;> by_cases y ∈ B <;> simp [*]
    omega
  all_goals exact sum_le_sum fun y _ => by by_cases y ∈ A <;> by_cases y ∈ B <;> simp [*]

theorem leave_grow (two : ∀ x, s x + (out x).card ≤ 2) (A : Finset W) :
    leave out s (grow out A) ≤ 2 * leave out s A := by
  have hs : A ⊆ grow out A := subset_union_left
  have new : (grow out A \ A).card ≤ ∑ x ∈ A, (out x \ A).card := by
    refine le_trans (card_le_card fun y hy => ?_) card_biUnion_le
    simp only [grow, mem_sdiff, mem_union, mem_biUnion] at hy ⊢
    obtain ⟨x, hx, h⟩ := hy.1.resolve_left hy.2
    exact ⟨x, hx, h, hy.2⟩
  have old : ∑ x ∈ A, (s x + (out x \ grow out A).card) = ∑ x ∈ A, s x := by
    refine sum_congr rfl fun x hx => ?_
    have : out x ⊆ grow out A := (subset_biUnion_of_mem out hx).trans subset_union_right
    rw [sdiff_eq_empty_iff_subset.2 this]; simp
  have rest : ∑ x ∈ grow out A \ A, (s x + (out x \ grow out A).card) ≤ (grow out A \ A).card • 2 :=
    sum_le_card_nsmul _ _ _ fun x _ => le_trans (Nat.add_le_add_left (card_le_card sdiff_subset) _) (two x)
  rw [leave, ← sum_sdiff hs, old, leave, sum_add_distrib (s := A)]
  rw [nsmul_eq_mul, Nat.cast_id] at rest
  omega
end Vrf.Math.Cut
