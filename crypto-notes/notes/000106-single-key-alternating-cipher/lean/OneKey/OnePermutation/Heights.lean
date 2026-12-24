import Mathlib

/-!
# Forests and heights

A multigraph is a forest exactly when every labelling of its edges by integers is the rise of some height function on its
vertices. We take this as the definition, since it is easy to maintain when trees are joined, and easy to use.
-/

namespace OneKey.OnePermutation
open Finset

/-- A directed multigraph with vertices `V`. Its edges are the members of `α` that satisfy `Has`. -/
structure Multigraph (α V : Type) where
  Has : α → Prop
  tail : α → V
  head : α → V

namespace Multigraph

variable {α V : Type} (F : Multigraph α V)

/-- How much the height function `φ` rises along an edge. -/
def rise (φ : V → ℤ) (e : α) : ℤ := φ (F.head e) - φ (F.tail e)

/-- The rises along the edges can be chosen freely. -/
def IsForest : Prop := ∀ a : α → ℤ, ∃ φ, ∀ e, F.Has e → F.rise φ e = a e

/-- `g i, …, g (j - 1)` is a directed walk. -/
structure IsWalk (i j : ℕ) (g : ℕ → α) : Prop where
  mem : ∀ t, i ≤ t → t < j → F.Has (g t)
  meet : ∀ t, i ≤ t → t + 1 < j → F.tail (g (t + 1)) = F.head (g t)

variable {F} {i j i' j' s t : ℕ} {g g' : ℕ → α}

theorem IsWalk.sum_rise (walk : F.IsWalk i j g) (φ : V → ℤ) (hs : i ≤ s) (le : s ≤ t) (ht : t < j) :
    ∑ m ∈ Ico s t, F.rise φ (g m) = φ (F.tail (g t)) - φ (F.tail (g s)) := by
  induction t, le using Nat.le_induction with
  | base => simp
  | succ t le ih =>
    rw [sum_Ico_succ_top le, ih (by omega), walk.meet t (by omega) ht, rise]
    omega

theorem IsWalk.total_rise (walk : F.IsWalk i (j + 1) g) (φ : V → ℤ) (le : i ≤ j) :
    ∑ m ∈ Ico i (j + 1), F.rise φ (g m) = φ (F.head (g j)) - φ (F.tail (g i)) := by
  rw [sum_Ico_succ_top le, walk.sum_rise φ le_rfl le j.lt_succ_self, rise]
  omega

theorem IsWalk.level (walk : F.IsWalk i j g) {φ : V → ℤ} (hφ : ∀ e, F.Has e → F.rise φ e = 1) (ht : i ≤ t ∧ t < j) :
    φ (F.tail (g t)) - φ (F.tail (g i)) = (t - i : ℕ) := by
  rw [← walk.sum_rise φ le_rfl ht.1 ht.2,
    sum_congr rfl fun m hm => hφ _ (walk.mem m (mem_Ico.1 hm).1 ((mem_Ico.1 hm).2.trans ht.2))]
  simp

/-- In a forest, two directed walks that part after a common edge never meet again. -/
theorem IsForest.next_eq (forest : F.IsForest) (walk : F.IsWalk i j g) (walk' : F.IsWalk i' j' g')
    {m n : ℕ} (hm : i ≤ m ∧ m < j) (hn : i ≤ n ∧ n < j) (hs : i' ≤ s) (lt : s < t) (ht : t < j')
    (first : g m = g' s) (again : g n = g' t) : m + 1 < j ∧ g (m + 1) = g' (s + 1) := by
  classical
  -- A height that rises by 1 along every edge shows that the two walks keep in step.
  have inStep (n t : ℕ) (hn : i ≤ n ∧ n < j) (ht : i' ≤ t ∧ t < j') (eq : g n = g' t) : n + s = m + t := by
    obtain ⟨φ, hφ⟩ := forest fun _ => 1
    have atFirst := walk.level hφ hm
    have atLast := walk.level hφ hn
    rw [first] at atFirst
    rw [eq] at atLast
    have := walk'.level hφ ht
    have := walk'.level hφ (t := s) (by omega)
    omega
  -- A height that rises only along the next edge of one walk shows that the other must use that edge too.
  obtain ⟨m', hm', eq⟩ : ∃ m', (i ≤ m' ∧ m' < j) ∧ g m' = g' (s + 1) := by
    by_contra! never
    have far : s + 1 < t := lt_of_le_of_ne lt fun eq => never n hn (by rw [again, ← eq])
    have order := inStep n t hn (by omega) again
    obtain ⟨φ, hφ⟩ := forest fun e => if e = g' (s + 1) then 1 else 0
    have flat : ∑ a ∈ Ico m n, F.rise φ (g a) = 0 := sum_eq_zero fun a ha => by
      rw [mem_Ico] at ha
      rw [hφ _ (walk.mem a (by omega) (by omega)), ite_eq_right (never a (by omega))]
    rw [walk.sum_rise φ hm.1 (by omega) hn.2, first, again, ← walk'.sum_rise φ hs lt.le ht,
      sum_congr rfl fun a ha => hφ _ (walk'.mem a (hs.trans (mem_Ico.1 ha).1) ((mem_Ico.1 ha).2.trans ht)),
      sum_eq_zero_iff_of_nonneg fun a _ => by split_ifs <;> omega] at flat
    simpa using flat (s + 1) (mem_Ico.2 ⟨s.le_succ, far⟩)
  obtain rfl : m' = m + 1 := by
    have := inStep m' (s + 1) hm' (by omega) eq
    omega
  exact ⟨hm'.2, eq⟩

end Multigraph
end OneKey.OnePermutation
