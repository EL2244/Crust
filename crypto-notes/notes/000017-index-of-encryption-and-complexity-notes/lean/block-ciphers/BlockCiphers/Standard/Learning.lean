import Mathlib
import Shared.Cryptography.Definitions.Attackers

/-! # Learning from random examples -/

noncomputable section
namespace BlockCiphers.Standard
open Complexity

variable {X Y : Type} {q : ℕ}

/-- A learner reads q examples (x, f x) and a new point, and guesses the value of f there. -/
abbrev Learner (X Y : Type) (q : ℕ) : Type := (Fin q → X × Y) × X → Y

/-- The probability that A guesses wrongly, when all the points are drawn independently from D. -/
def predictionError (A : Learner X Y q) (f : X → Y) (D : Law X) : ℝ :=
  ((D.iid (Fin q)).prod D).pr fun (x, new) => A (fun i => (x i, f (x i)), new) ≠ f new

/-- One probabilistic circuit of size S, given S examples, has error at most ε for all functions f and distributions D with
`task f D`. A probabilistic circuit is a uniformly chosen member of a finite family of circuits. -/
def CanLearn [Bits X] [Bits Y] (task : (X → Y) → Law X → Prop) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ (r : ℕ) (A : Fin (r + 1) → Learner X Y S), (∀ j, HasCirc (A j) S) ∧
    ∀ f D, task f D → ((unif (Fin (r + 1))).ex fun j => predictionError (A j) f D) ≤ ε

end BlockCiphers.Standard
