import Mathlib

/-!
# Histories

Section 16.1. Each variable y has a neighbourhood `V y` of gates, and two variables are adjacent if their neighbourhoods
meet. A trial adds the history of a variable to a starting set, and then the variable itself. If a gate can rise only α
times along a chain, then on average over the depth of the histories it rises in hardly more than α trials.
-/

namespace Majority.Circuits
open Finset

variable {ι γ : Type} [LinearOrder ι] [DecidableEq γ] (V : ι → Finset γ) (Λ : Finset ι)

/-- The variables of `Λ` that come before `y` and are adjacent to it. -/
def earlier (y : ι) : Finset ι := {z ∈ Λ | z < y ∧ ∃ w ∈ V y, w ∈ V z}

/-- H(y, t): the earlier variables adjacent to `y`, the still earlier ones adjacent to those, and so on for `t`
steps. -/
def history : ℕ → ι → Finset ι
  | 0, _ => ∅
  | t + 1, y => (earlier V Λ y).biUnion fun z => insert z (history t z)

variable {V Λ}

theorem of_mem_history {t : ℕ} {y z : ι} (h : z ∈ history V Λ t y) : z ∈ Λ ∧ z < y := by
  induction t generalizing y with
  | zero => simp [history] at h
  | succ t ih =>
    obtain ⟨u, hu, hz⟩ := mem_biUnion.1 h
    obtain ⟨mem, lt, -⟩ := mem_filter.1 hu
    obtain rfl | hz := mem_insert.1 hz
    exacts [⟨mem, lt⟩, ⟨(ih hz).1, (ih hz).2.trans lt⟩]

/-- Equation (16.4): the trial of an earlier adjacent variable is part of a history that is one step deeper. -/
theorem history_nested {y z : ι} {w : γ} (hz : z ∈ Λ) (lt : z < y) (wy : w ∈ V y) (wz : w ∈ V z) (t : ℕ) :
    insert z (history V Λ t z) ⊆ history V Λ (t + 1) y :=
  fun _ h => mem_biUnion.2 ⟨z, mem_filter.2 ⟨hz, lt, w, wy, wz⟩, h⟩

theorem card_history_lt {D : ℕ} (sparse : ∀ y ∈ Λ, #(earlier V Λ y) < D) (t : ℕ) {y : ι} (hy : y ∈ Λ) :
    #(history V Λ t y) < D ^ t := by
  induction t generalizing y with
  | zero => simp [history]
  | succ t ih =>
    calc _ ≤ #(earlier V Λ y) * D ^ t :=
          card_biUnion_le_card_mul _ _ _ fun z hz => (card_insert_le _ _).trans (ih (mem_filter.1 hz).1)
      _ < D ^ (t + 1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (sparse y hy) (Nat.pow_pos (Nat.zero_lt_of_lt (sparse y hy)))

/-- If each variable ends no higher than the later ones start, then the total rise is at most the highest end. -/
private theorem sum_le_of_nested {s : Finset ι} {start finish : ι → ℕ} (h : ∀ z ∈ s, ∀ y ∈ s, z < y → finish z ≤ start y)
    {B : ℕ} (hB : ∀ y ∈ s, finish y ≤ B) : ∑ y ∈ s, finish y ≤ B + ∑ y ∈ s, start y := by
  induction s using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert y s last ih =>
    have new : y ∉ s := fun hy => lt_irrefl y (last y hy)
    have rest := ih (fun z hz u hu => h z (mem_insert_of_mem hz) u (mem_insert_of_mem hu))
      fun z hz => h z (mem_insert_of_mem hz) y (mem_insert_self y s) (last z hz)
    have top := hB y (mem_insert_self y s)
    rw [sum_insert new, sum_insert new]
    omega

/-- **Lemma 16.3,** for one gate `w`, whose changes are counted by the monotone function `φ`. -/
theorem sum_rises_le {φ : Finset ι → ℕ} {α m : ℕ} (mono : Monotone φ) (bound : ∀ S, φ S ≤ α) (w : γ)
    (few : #{y ∈ Λ | w ∈ V y} ≤ m) (S : Finset ι) (q : ℕ) :
    ∑ t ∈ range q, ∑ y ∈ Λ with w ∈ V y,
      (if φ (S ∪ history V Λ (t + 1) y) < φ (insert y (S ∪ history V Λ (t + 1) y)) then 1 else 0) ≤ (q + m) * α := by
  suffices telescope : ∑ t ∈ range q, ∑ y ∈ Λ with w ∈ V y,
      (if φ (S ∪ history V Λ (t + 1) y) < φ (insert y (S ∪ history V Λ (t + 1) y)) then 1 else 0) ≤
        q * α + ∑ y ∈ Λ with w ∈ V y, φ (S ∪ history V Λ (q + 1) y) by
    rw [add_mul]
    refine telescope.trans (Nat.add_le_add_left ?_ _)
    exact (sum_le_card_nsmul _ _ α fun _ _ => bound _).trans (Nat.mul_le_mul_right α few)
  induction q with
  | zero => simp
  | succ q ih =>
    have nested : ∑ y ∈ Λ with w ∈ V y, φ (insert y (S ∪ history V Λ (q + 1) y)) ≤
        α + ∑ y ∈ Λ with w ∈ V y, φ (S ∪ history V Λ (q + 1 + 1) y) := by
      refine sum_le_of_nested (fun z hz y hy lt => mono ?_) fun _ _ => bound _
      rw [mem_filter] at hz hy
      rw [← union_insert]
      exact union_subset_union_right (history_nested hz.1 lt hy.2 hz.2 _)
    have rises : ∑ y ∈ Λ with w ∈ V y,
        ((if φ (S ∪ history V Λ (q + 1) y) < φ (insert y (S ∪ history V Λ (q + 1) y)) then 1 else 0) +
        φ (S ∪ history V Λ (q + 1) y)) ≤ ∑ y ∈ Λ with w ∈ V y, φ (insert y (S ∪ history V Λ (q + 1) y)) :=
      sum_le_sum fun y _ => by have := mono (subset_insert y (S ∪ history V Λ (q + 1) y)); split_ifs <;> omega
    rw [sum_add_distrib] at rises
    rw [sum_range_succ, add_mul]
    omega

end Majority.Circuits
