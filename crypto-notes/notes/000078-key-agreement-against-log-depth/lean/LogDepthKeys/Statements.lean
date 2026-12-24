import LogDepthKeys.Definitions

/-!
# The results

This file has the main theorem and the reduction behind it. The one-party puzzle is stated in `Puzzle.Statement`, guess
or ask for one bit in `Protocol.Statement`, the theorem on affine messages in `Affine.Statement`, and the results on
other classes in `Classes.Statements`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real Matrix

/-- The three parts of Theorem 1.1. -/
structure IsLogDepthKeyAgreement (P : ℕ → Protocol) : Prop where
  /-- (a) Polynomial size, logarithmic depth, few messages, and a negligible error. -/
  efficient : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (P n).size ≤ n ^ C ∧ (P n).DepthAtMost (C * logb 2 n) ∧
    (P n).messages ≤ C * (logb 2 n) ^ (0.01 : ℝ) ∧ (P n).error ≤ (n : ℝ) ^ (-logb 2 n / 2)
  /-- (b) If `NC ≠ NC¹`, the key is hidden from logarithmic depth at infinitely many sizes. -/
  secure : Separation → ∃ I : Set ℕ, I.Infinite ∧ HiddenFromNC1 (fun n => (P n).session) I
  /-- (c) Slightly more depth finds the key. -/
  attack : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ E, HasCircuit E (n ^ C) (C * (logb 2 n) ^ (1.01 : ℝ)) ∧
    1 / 2 - (n : ℝ) ^ (-logb 2 n / 2) ≤ advantage (P n).session E

/-- **Theorem 1.1.** -/
def KeyAgreement : Prop := ∃ P : ℕ → Protocol, IsLogDepthKeyAgreement P

/-- Every input `z` of `f` can be disguised as a sample from `μ`, up to the statistical distance `ε`: the string is a
random affine image of `z`, and the key is `f z` plus a known bit. -/
def Disguises {ι κ : Type} [Fintype ι] (μ : Law ((κ → F2) × F2)) (f : (ι → F2) → F2) (ε : ℝ) : Prop :=
  ∃ ν : Law (Matrix κ ι F2 × (κ → F2) × F2), ∀ z, Close ε (ν.map fun (A, b, γ) => (A *ᵥ z + b, f z + γ)) μ

/-- **Theorem 6.1, the reduction from the worst case to the average case.** It needs no assumption. -/
def Reduction : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (ℓ : ℕ) (f : Str ℓ → F2), HasCircuit f (2 ^ u) ((u : ℝ) ^ (1 + c)) →
    ∃ P : Protocol,
      (P.size ≤ 2 ^ (C * u) ∧ P.DepthAtMost (C * u) ∧ P.messages ≤ 3 * (u : ℝ) ^ (0.01 : ℝ) + 4 ∧
        P.error ≤ 1 / 2 ^ (u ^ 2)) ∧
      Disguises P.session f (1 / 2 ^ (u ^ 2)) ∧
      ∃ E, HasCircuit E (2 ^ (C * u)) (C * (u : ℝ) ^ (1.01 : ℝ)) ∧ 1 / 2 - 1 / 2 ^ (u ^ 2) ≤ advantage P.session E

/-! ## Tests of the model -/

/-- The depth of a protocol is at least that of its joint circuit, which is the paper's measure. -/
def DepthOfJointCircuit : Prop := ∀ (P : Protocol) (depth : ℝ), P.DepthAtMost depth → P.circuit.DepthAtMost ⌊depth⌋₊

/-- The parties communicate only through the transcript. Every bit that a party sends or outputs is determined by its
own coins and the messages of earlier turns. -/
def NoSideChannel : Prop :=
  ∀ (P : Protocol) (k : Fin P.length ⊕ Party) (r r' : Str P.coins),
    (∀ c, P.owner (.input c) = P.owner (P.circuit.out k) → r c = r' c) →
    (∀ i, P.turn (P.sent i) < P.turn (P.circuit.out k) → P.transcript r i = P.transcript r' i) →
    run P.circuit r k = run P.circuit r' k

/-- No protocol is secure unconditionally: some function of the transcript guesses the key as well as Bob does. -/
def UnboundedEavesdropperWins : Prop := ∀ P : Protocol, ∃ E, 1 / 2 - P.error ≤ advantage P.session E

end LogDepthKeys
