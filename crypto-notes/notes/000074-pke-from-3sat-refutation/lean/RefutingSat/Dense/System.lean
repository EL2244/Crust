import RefutingSat.Circuits.Sampling
import Shared.Probability.Fourier.Cube

/-!
# What the walks need from a dense formula

The clauses are read as equations in three variables, of which a few are wrong. Trees of equations give steps that absorb
a variable. This file says what is used of both, so that the rest of the argument need not look at formulas or trees.

One large number `Λ` measures everything. A state has at most `Λ` bits, and `Λ` is a small power of the number of variables.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography

/-- A system of equations in the variables `V`, with its steps. A state is a family of variables indexed by `I`. -/
structure System (V I : Type) where
  /-- A random equation of the variable `a`. The triple `(b, c, y)` stands for `x a + x b + x c = y`. -/
  equation : V → Law (V × V × F2)
  /-- A step that absorbs `a` from the state `S`. The pair `(S', y)` stands for `x a + x(S) + x(S') = y`. -/
  step : V → (I → V) → Law ((I → V) × F2)

variable {V I X : Type} [Fintype V] [Nonempty V] [Fintype I]

/-- The share of wrong equations, and the tolerance of the tests. -/
def tolerance (Λ : ℕ) : ℝ := 1 / Λ ^ 40

namespace System
variable (H : System V I)

/-- The share of the equations that `x` violates. -/
def error (x : V → F2) : ℝ := (unif V).ex fun a => (H.equation a).pr fun e => x a + x e.1 + x e.2.1 ≠ e.2.2

/-- The probability that `x` violates the equation of a step that absorbs `a` from a uniform state. -/
def stepError (x : V → F2) (a : V) : ℝ :=
  (unif (I → V)).ex fun S => (H.step a S).pr fun s => x a + ∑ i, x (S i) + ∑ i, x (s.1 i) ≠ s.2

/-- The system with all right sides set to 0. The difference of two solutions solves it. -/
def homogeneous : System V I where
  equation a := (H.equation a).map fun e => (e.1, e.2.1, 0)
  step a S := (H.step a S).map fun s => (s.1, 0)

/-- What the tests of randomness certify (Definition 10.3 and Lemma 10.6(a)). -/
structure Quasirandom (Λ : ℕ) : Prop where
  few_slots : 2 * Fintype.card I ≤ Λ
  few_states : Fintype.card V ^ Fintype.card I ≤ 2 ^ Λ
  /-- Moving from a variable to the second variable of one of its equations is a very good expander. -/
  mixes_second (f : V → ℝ) : ((unif V).ex fun a => (((H.equation a).ex fun e => f e.1) - (unif V).ex f) ^ 2) ≤
    tolerance Λ ^ 2 * (unif V).ex fun a => f a ^ 2
  /-- So is moving to the third. -/
  mixes_third (f : V → ℝ) : ((unif V).ex fun a => (((H.equation a).ex fun e => f e.2.1) - (unif V).ex f) ^ 2) ≤
    tolerance Λ ^ 2 * (unif V).ex fun a => f a ^ 2
  /-- A step is as likely as its reverse. -/
  reversible (a : V) (S S' : I → V) : (H.step a S).pr (·.1 = S') = (H.step a S').pr (·.1 = S)
  /-- An assignment that satisfies nearly all equations satisfies nearly all steps. -/
  absorbs (x : V → F2) : (unif V).ex (H.stepError x) ≤ Λ * (H.error x + tolerance Λ)
  absorbs_homogeneous (z : V → F2) :
    (unif V).ex (H.homogeneous.stepError z) ≤ Λ * (H.homogeneous.error z + tolerance Λ)

/-- The system passes the tests and has a solution with few errors, as that of a satisfiable formula does. -/
def Solvable (Λ : ℕ) : Prop := H.Quasirandom Λ ∧ ∃ x, H.error x ≤ tolerance Λ

end System

/-- Small circuits with coins draw the equations and the steps of the system `H Φ` from the input `Φ`. -/
structure Explicit [Bits X] {n : ℕ} (N d : ℕ) (H : X → System (Fin n) I) : Prop where
  short : len X ≤ N
  few_variables : n ≤ N
  few_slots : Fintype.card I ≤ N
  equation (a : Fin n) : Sampled (Easy N d) fun Φ => (H Φ).equation a
  step (a : Fin n) : Sampled (fun f : _ → (I → Fin n) × F2 => (∀ i, Easy N d fun p => (f p).1 i) ∧ Easy N d fun p => (f p).2)
    fun p : X × (I → Fin n) => (H p.1).step a p.2

/-- No circuit of size `S` accepts all solvable systems and rejects all that are far from having a solution. -/
def HardToTell [Bits X] (Λ S : ℕ) (H : X → System V I) : Prop :=
  ∀ A : X → F2, HasCirc A S → (∀ Φ, (H Φ).Solvable Λ → A Φ = 1) → ∃ Φ, A Φ = 1 ∧ ∀ x, 1 / 4 < (H Φ).error x

/-! ## Walks that hide a coin -/

/-- The outcome of a walk: its first and last state, the sum `ℓ` of the right sides that it used, and its coin `σ`. -/
abbrev Walk (V I : Type) : Type := (I ⊕ I → V) × F2 × F2

/-- A random walk for the variable `p` is as Section 4.2 asks, for the assignment `x`. -/
structure Reliable (Λ : ℕ) (x : V → F2) (p : V) (walk : Law (Walk V I)) : Prop where
  /-- Nearly always `ℓ = x(endpoints) + σ x(p)`. -/
  correct : (walk.pr fun w => w.2.1 ≠ ∑ i, x (w.1 i) + w.2.2 * x p) ≤ 1 / Λ
  /-- The endpoints say little about the coin. -/
  hides (guess : (I ⊕ I → V) → ℝ) : (∀ e, |guess e| ≤ 1) → (walk.ex fun w => guess w.1 * bitSign w.2.2) ≤ 1 / 4
  /-- Each variable of the endpoints is uniform. -/
  uniform (i : I ⊕ I) : (walk.map fun w => w.1 i) = unif V

/-- For one assignment that satisfies nearly all the equations, nearly all variables have reliable walks. -/
def System.HasReliableWalks (H : System V I) (Λ : ℕ) (walk : V → Law (Walk V I)) : Prop :=
  ∃ x, H.error x ≤ 1 / Λ ^ 2 ∧ ((unif V).pr fun p => ¬Reliable Λ x p (walk p)) ≤ 1 / Λ ^ 2

end RefutingSat.Dense
