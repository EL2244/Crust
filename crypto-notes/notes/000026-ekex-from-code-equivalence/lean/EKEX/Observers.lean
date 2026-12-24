import EKEX.Cost.Samples

/-! # Observers, and what they cannot tell apart

An observer reads a classical input and outputs a sign. All that matters of it is its bias, the mean of that sign, as a
function of the input. The hybrid arguments use only that an observer can be given an input prepared by a classical
circuit, so they are stated for any class of observers with this property. -/

noncomputable section
namespace EKEX
open Complexity

/-- Keep a sign (`some false`), negate it (`some true`), or replace it by a uniform one (`none`). -/
def weight : Option Bool → ℝ
  | none => 0
  | some false => 1
  | some true => -1

theorem len_answer : len (Option Bool) = 2 := (Nat.card_eq_fintype_card (α := Unit ⊕ Unit)).trans rfl

structure Observers : Type 1 where
  /-- `φ` is the bias of an observer of size at most `T`. -/
  Bias : ∀ {α : Type} [Bits α], (φ : α → ℝ) → (T : ℝ) → Prop
  abs_le : ∀ {α : Type} [Bits α] {φ : α → ℝ} {T : ℝ}, Bias φ T → ∀ x, |φ x| ≤ 1
  mono : ∀ {α : Type} [Bits α] {φ : α → ℝ} {T T' : ℝ}, Bias φ T → T ≤ T' → Bias φ T'
  /-- A classical circuit draws the observer's input, and decides what to do with its output. -/
  signed : ∀ {α β : Type} [Bits α] [Bits β] {φ : β → ℝ} {T : ℝ} {K : α → Law (β × Option Bool)} {s : ℕ},
    Bias φ T → Samples K s → len α + len β ≤ s →
      Bias (fun x => (K x).ex fun y => weight y.2 * φ y.1) (T + 2 ^ 20 * (s + 1))

/-- A bound on the gates of every classical circuit that prepares an observer's input. It is generous: observers have at
least 2¹³⁵ gates. -/
def preparation : ℕ := 2 ^ 100

/-- What one preparation adds to the size of an observer. -/
def overhead : ℝ := 2 ^ 121

/-- `K` may be used to prepare an observer's input. -/
structure Cheap {α β : Type} [Bits α] [Bits β] (K : α → Law β) : Prop where
  samples : Samples K preparation
  short : len α + len β ≤ preparation

/-- An observer of size `T` whose bias stays in an interval of length `2 ρ` has means under `μ` and `ν` that differ by at
most `τ ρ + ε`. Roughly, `τ` is the share of inputs on which she may see everything, and `ε` is what she may see of the
others. -/
def Observers.Indist (O : Observers) (T τ ε : ℝ) {α : Type} [Bits α] (μ ν : Law α) : Prop :=
  ∀ (φ : α → ℝ) (ρ : ℝ), O.Bias φ T → (∀ x y, φ x - φ y ≤ 2 * ρ) → |μ.ex φ - ν.ex φ| ≤ τ * ρ + ε

end EKEX
