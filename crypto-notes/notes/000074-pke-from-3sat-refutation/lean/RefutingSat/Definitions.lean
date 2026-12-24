import Mathlib
import Shared.Cryptography.Definitions.Attackers

/-!
# Refuting random formulas

These are the only notions of our own that the two main theorems mention. Circuits, encryption, obfuscation and LPN are
those of the shared library.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter

/-- A clause lists `k` variables, each with a sign. A circuit reads the variables in binary. -/
abbrev Clause (k n : ℕ) : Type := Fin k → Fin n × F2

/-- A formula with `n` variables and `m` clauses of width `k`. -/
abbrev Formula (k n m : ℕ) : Type := Fin m → Clause k n

variable {k n m : ℕ}

/-- An assignment falsifies a clause if it gives each of its variables the value of the sign. -/
def Falsifies (x : Fin n → F2) (C : Clause k n) : Prop := ∀ l, x (C l).1 = (C l).2

/-- Some assignment falsifies none of the clauses. -/
def Satisfiable (Φ : Formula k n m) : Prop := ∃ x, ∀ i, ¬Falsifies x (Φ i)

/-- No variable occurs twice in the clause. -/
def Distinct (C : Clause k n) : Prop := Function.Injective fun l => (C l).1

/-- The two usual kinds of random clause. The main theorems hold for both. -/
inductive Model
  /-- All clauses are equally likely. -/
  | uniform
  /-- The clause is uniform among those with distinct variables. There are some as soon as `k ≤ n`. -/
  | distinct

def randomClause (k n : ℕ) [NeZero n] : Model → Law (Clause k n)
  | .uniform => unif (Clause k n)
  | .distinct => (unif (Clause k n)).cond Distinct

/-- A random formula has independent clauses. -/
def randomFormula (model : Model) (k n m : ℕ) [NeZero n] : Law (Formula k n m) :=
  (randomClause k n model).iid (Fin m)

/-- A test **refutes** random formulas if it accepts at least half of them, and never accepts a satisfiable formula. -/
def Refutes [NeZero n] (model : Model) (A : Formula k n m → F2) : Prop :=
  1 / 2 ≤ (randomFormula model k n m).pr (A · = 1) ∧ ∀ Φ, A Φ = 1 → ¬Satisfiable Φ

/-- No circuit with at most `S` gates refutes random formulas of this shape. -/
def HardToRefute (model : Model) (k n m S : ℕ) [NeZero n] : Prop :=
  ∀ A : Formula k n m → F2, HasCirc A S → ¬Refutes model A

/-- **The hypothesis.** For all large `n`, circuits of size `size n` cannot refute random `k`-SAT formulas with `n`
variables and `clauses n` clauses. We assume this only when `n` is a power of two. -/
def RefutationIsHard (model : Model) (k : ℕ) (clauses size : ℝ → ℝ) : Prop :=
  ∀ᶠ v : ℕ in atTop, HardToRefute model k (2 ^ v) ⌊clauses (2 ^ v)⌋₊ ⌊size (2 ^ v)⌋₊

end RefutingSat
