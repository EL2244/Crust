import Shared.Complexity.Definitions.Oracle
import Shared.Complexity.Definitions.Circuit
import Shared.Cryptography.Definitions.Algorithms

/-!
# Machines and circuits with an oracle

Honest algorithms and the eavesdropper are polynomial-time Turing machines. The attackers who are to fail are circuits,
which may depend on the oracle in any way. All of them may query the oracle.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-- An oracle answers every string with one bit. -/
abbrev Oracle : Type := List Bool → Bool

/-- The bits of `x`, as a circuit reads or writes them. -/
def bitsOf {X : Type} [Bits X] (x : X) : Idx X → Bool := fun i => bit i x = 1

namespace Oracle
variable (O : Oracle)

/-! ## Machines

A natural number in the input, such as the parameter `n`, is written in unary. -/

section Machines
variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- One machine with the oracle turns the code of `a` into the code of `f a` in polynomial time. -/
def Computes (f : ∀ a, Y a) : Prop := PolyTimeWith O fun a => encode (f a)

/-- The same for a family of functions: the machine is given `a` and `x`, and computes `f a x`. -/
protected def Efficient (f : ∀ a, X a → Y a) : Prop := O.Computes fun p : Σ a, X a => f p.1 p.2

/-- Given `a`, one machine with the oracle and with fair coins draws exactly from `μ a` in polynomial time. -/
def Draws (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (g : ∀ a, Str (coins a) → Y a), PolyTime coins ∧ O.Efficient g ∧ ∀ a, μ a = law (g a)

/-- Fair coins cannot give a uniform permutation exactly. So a sampler for `μ a` is told a precision `k`, and comes
within statistical distance `2 ^ (-k)`. It never outputs anything that `μ a` could not. -/
def Samples (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ ν : ∀ p : α × ℕ, Law (Y p.1), O.Draws ν ∧
    ∀ a k, Close (1 / 2 ^ k) (ν (a, k)) (μ a) ∧ (ν (a, k)).support ⊆ (μ a).support

end Machines

/-! ## Circuits

Coins would not help a circuit, since the best ones can be wired in as constants. -/

/-- A circuit of at most `S` gates computes `A`. A gate is any function of two bits, or asks the oracle about a string of
at most `S` bits. This is more than the paper allows, which charges an oracle gate for each of its wires. -/
def HasCircuit {ι κ : Type} (S : ℝ) (A : (ι → Bool) → κ → Bool) : Prop := MapInSize (.oracle O ⌊S⌋₊) A ⌊S⌋₊

variable {X Y : Type} [Bits X] [Bits Y]

/-- No circuit of size `S` tells `μ` from `ν` with advantage above `1 / S`. -/
def HardToDistinguish (S : ℝ) (μ ν : Law X) : Prop :=
  ∀ D : (Idx X → Bool) → Unit → Bool, O.HasCircuit S D →
    |(μ.pr fun x => D (bitsOf x) ()) - ν.pr fun x => D (bitsOf x) ()| ≤ 1 / S

/-- Given an `x` drawn from `μ`, no circuit of size `S` writes down a `y` with `solves x y` with probability above
`1 / S`. -/
def HardToSolve (S : ℝ) (μ : Law X) (solves : X → Y → Prop) : Prop :=
  ∀ A : (Idx X → Bool) → Idx Y → Bool, O.HasCircuit S A →
    (μ.pr fun x => ∃ y, A (bitsOf x) = bitsOf y ∧ solves x y) ≤ 1 / S

end Oracle
end OneWayActions
