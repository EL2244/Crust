import Mathlib
/-!
# Shifting a row by one share at a time

A row of bits is indexed by a group `P` of positions. In round `l` it is shifted by `shift l`, and `mask l` is added to it.
The sum of two bits is their exclusive or.
-/
namespace CircuitBounds.Masking
open Finset
variable {q : ℕ} {P : Type} [AddCommGroup P] (start : P → Bool) (shift : Fin q → P) (mask : Fin q → P → Bool)

/-- The row after `t` rounds. -/
def rounds : ℕ → P → Bool
  | 0, σ => start σ
  | t + 1, σ => if lt : t < q then rounds t (σ + shift ⟨t, lt⟩) + mask ⟨t, lt⟩ σ else rounds t σ

theorem rounds_succ (l : Fin q) (σ : P) :
    rounds start shift mask (l + 1) σ = rounds start shift mask l (σ + shift l) + mask l σ := by
  rw [rounds, dite_eq_left l.isLt]

/-- The total shift in the rounds after `l`. -/
def shiftAfter (l : Fin q) : P := ∑ l' > l, shift l'

/-- In the end the row has been shifted by all the shares, and each mask by the shares of the later rounds. -/
theorem rounds_all (σ : P) :
    rounds start shift mask q σ = start (σ + ∑ l, shift l) + ∑ l, mask l (σ + shiftAfter shift l) := by
  suffices h : ∀ t ≤ q, rounds start shift mask q σ = rounds start shift mask t (σ + ∑ l with t ≤ l.val, shift l) +
      ∑ l with t ≤ l.val, mask l (σ + shiftAfter shift l) by
    simpa [rounds] using h 0 q.zero_le
  intro t le
  induction le using Nat.decreasingInduction with
  | self => simp [← not_lt]
  | of_succ t lt ih =>
    obtain ⟨l, rfl⟩ : ∃ l : Fin q, l.val = t := ⟨⟨t, lt⟩, rfl⟩
    simp only [Nat.add_one_le_iff, Fin.val_fin_lt, Fin.val_fin_le, filter_lt_eq_Ioi, filter_le_eq_Ici] at ih ⊢
    rw [ih, rounds_succ, ← sum_Ioi_add_eq_sum_Ici (f := shift), ← add_sum_Ioi_eq_sum_Ici, shiftAfter, add_assoc, add_assoc]

end CircuitBounds.Masking
