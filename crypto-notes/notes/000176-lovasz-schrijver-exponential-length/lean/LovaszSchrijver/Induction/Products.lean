import Mathlib

/-!
# Products of functions of the column

In a fixed row, a summand is a product of a few functions of the column, each shifted by a constant that depends on the
row. The rows are far too many to prepare for, but all these products lie in the span of a few monomials.

For sets of functions, `A * B` is the set of products of a member of `A` and a member of `B`, so `A ^ n` is the set of
monomials of degree `n`. Their span is the `n`th power of the span of `A`.
-/

noncomputable section

namespace LSLowerBound
open Finset
open scoped Classical Pointwise
variable {Y : Type}

/-- The functions `(f - t)₊`, for a member `f` of `A` and a threshold `t`. -/
def excesses (A : Finset (Y → ℝ)) (Θ : Finset ℝ) : Finset (Y → ℝ) := image₂ (fun f t y => max (f y - t) 0) A Θ

variable {A : Finset (Y → ℝ)} {Θ : Finset ℝ} {f g : Y → ℝ} {a b : ℕ} {M : ℝ}

theorem monomials_nonneg (h : ∀ g ∈ A, ∀ y, 0 ≤ g y) (n : ℕ) : ∀ f ∈ A ^ n, ∀ y, 0 ≤ f y := by
  induction n with
  | zero => simp
  | succ n ih => exact pow_succ A n ▸ forall_mem_image₂.2 fun f hf g hg y => mul_nonneg (ih f hf y) (h g hg y)

/-- Shifting a factor by a constant does not leave the span. -/
theorem add_const_mem_span (one : 1 ∈ A) (hg : g ∈ A) (c : ℝ) : (g · + c) ∈ Submodule.span ℝ (A : Set (Y → ℝ)) := by
  rw [show (g · + c) = g + c • 1 by ext; simp]
  exact add_mem (Submodule.subset_span hg) (Submodule.smul_mem _ c (Submodule.subset_span one))

theorem excesses_nonneg : ∀ f ∈ excesses A Θ, ∀ y, 0 ≤ f y := forall_mem_image₂.2 fun _ _ _ _ _ => le_max_right ..

theorem mem_excesses_of_nonneg (hf : f ∈ A) (zero : 0 ∈ Θ) (nonneg : ∀ y, 0 ≤ f y) : f ∈ excesses A Θ :=
  mem_image₂.2 ⟨f, hf, 0, zero, by simp [nonneg]⟩

theorem card_image₂_le_pow {α β γ : Type} [DecidableEq γ] {op : α → β → γ} {A : Finset α} {B : Finset β}
    (hA : #A ≤ M ^ a) (hB : #B ≤ M ^ b) : #(image₂ op A B) ≤ M ^ (a + b) :=
  calc _ ≤ (#A * #B : ℝ) := by exact_mod_cast card_image₂_le op A B
    _ ≤ _ := pow_add M a b ▸ mul_le_mul hA hB (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hA)

theorem card_monomials_le (hA : #A ≤ M ^ a) (n : ℕ) : #(A ^ n) ≤ M ^ (a * n) :=
  calc _ ≤ (#A : ℝ) ^ n := by exact_mod_cast card_pow_le
    _ ≤ _ := by rw [pow_mul]; gcongr

end LSLowerBound
