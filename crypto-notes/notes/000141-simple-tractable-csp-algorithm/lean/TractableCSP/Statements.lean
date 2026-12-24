import TractableCSP.Definitions
import TractableCSP.RankLogic.Definitions
import Shared.Complexity.Definitions.Classes

/-!
# The statements

The results of "A Simple Algorithm for All Tractable Finite-Domain Constraint Satisfaction Problems". Time is counted on
multitape Turing machines. All of these are proved with no hypotheses, in `Main.lean` and `RunningTime.lean`.
-/

namespace TractableCSP
open Finset Complexity

/-! ## The algorithm is correct -/

/-- The language has at most d values, relations of arity at most r, and a Taylor polymorphism. -/
def TractableWithin {D : Type} [Fintype D] (d r : ℕ) (Γ : ConstraintLanguage D) : Prop :=
  Fintype.card D ≤ d ∧ (∀ i, Γ.arity i ≤ r) ∧ Tractable Γ

/-- On all such languages, the algorithm of level k accepts exactly the instances that have a solution. -/
def CorrectAt (d r k : ℕ) : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D), TractableWithin d r Γ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V), Accepts k d I ↔ HasSolution I

/-- **Theorem 1.2.** The algorithm is correct from some level on, which depends only on d and r. -/
def MainTheorem : Prop :=
  ∀ d r, 2 ≤ d → 2 ≤ r → ∃ k₀, ∀ k, k₀ ≤ k → CorrectAt d r k

/-- The paper's bound on the level. For d = 2 and r = 3 it is 13152256. -/
def levelBound (d r : ℕ) : ℕ := r * (2 ^ d * r) ^ (d * r) + 8 ^ d * d ^ d ^ 4

/-- **Remark 5.3.** That bound is such a level. -/
def ExplicitLevel : Prop :=
  ∀ d r, 2 ≤ d → 2 ≤ r → ∀ k, levelBound d r ≤ k → CorrectAt d r k

/-- **Section 1.2.** For constraints on three bits, level 3 is adequate. -/
def LevelThreeForBits : Prop :=
  ∀ k, 3 ≤ k → CorrectAt 2 3 k

/-! ## Running time, and the dichotomy -/

/-- An input is a number n, in unary, and a list of constraints on n variables. -/
abbrev Input {D : Type} (Γ : ConstraintLanguage D) := Σ n, Instance Γ (Fin n)

/-- The decision problem of a language. -/
def CSP {D : Type} (Γ : ConstraintLanguage D) : Set (Input Γ) := {I | HasSolution I.2}

/-- A language on q values, written out: each relation is its arity and the set of its tuples. -/
abbrev WrittenLanguage (q : ℕ) := List (Σ r, Finset (Fin r → Fin q))

def languageOf {q : ℕ} (T : WrittenLanguage q) : ConstraintLanguage (Fin q) :=
  ⟨T.length, fun i => (T.get i).1, fun i => {t | t ∈ (T.get i).2}⟩

open Classical in
/-- **One machine runs the algorithm in time n^O(k).** It is given k, d, any language on q values and an instance on n
variables. It finds the algorithm's answer in time polynomial in (q n + 1)^k and the length of its input. -/
def RunningTime : Prop :=
  PolyTimeIn (α := ℕ × ℕ × Σ (q : ℕ) (T : WrittenLanguage q), Input (languageOf T))
    (fun (k, _, ⟨q, _, n, _⟩) => (q * n + 1) ^ k) (fun (k, d, ⟨_, _, _, I⟩) => decide (Accepts k d I))

/-- **Section 1.1.** For each fixed language and level, the algorithm runs in polynomial time. -/
def PolynomialTime : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D) (k d : ℕ), PolyDecidable {I : Input Γ | Accepts k d I.2}

/-- **The dichotomy theorem** of Bulatov and Zhuk. Its second half is Theorem 12.1. -/
def Dichotomy : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D),
    (Tractable Γ → language (CSP Γ) ∈ P) ∧ (¬ Tractable Γ → CompleteFor NP (CSP Γ))

/-! ## What the test means -/

open Classical in
/-- **Section 2.1 and Lemma 4.2.** The linear system is solvable modulo p if and only if there is a table of full
assignments, with 1 row modulo p, in which each mistake appears a multiple of p times. The mistakes are the assignments
outside Z and the other assignments to the variables of z. -/
def MistakesCancel : Prop :=
  ∀ (D V : Type) [Fintype D] [Nonempty D] [Fintype V] [DecidableEq V] (p k : ℕ) (Z : Set (Partial V D)) (z : Partial V D),
    p.Prime → #(vars z) ≤ k →
    (Extendable (ZMod p) k Z z ↔ ∃ (m : ℕ) (row : Fin m → V → D), m % p = 1 ∧
      ∀ y, #(vars y) ≤ k → y ∉ Z ∨ (vars y = vars z ∧ y ≠ z) → p ∣ #{i | ∀ v ∈ vars y, y v = some (row i v)})

/-! ## Two corollaries -/

/-- **The algorithm is a weakening of cohomological k-consistency,** and neither rejects an instance with a solution.
This holds for every language and at every level. -/
def Weakening : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] [DecidableEq V] (Γ : ConstraintLanguage D) (I : Instance Γ V) (k d : ℕ),
    (HasSolution I → CohomologicalAccepts k I) ∧ (CohomologicalAccepts k I → Accepts k d I)

/-- **Corollary 11.1.** Cohomological k-consistency solves every tractable language. -/
def CohomologicalCorollary : Prop :=
  ∀ d r, 2 ≤ d → 2 ≤ r → ∀ k, levelBound d r ≤ k →
    ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D), TractableWithin d r Γ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V), CohomologicalAccepts k I ↔ HasSolution I

/-- **Corollary 11.2.** The problem of every tractable language is defined by a sentence of fixed-point logic with rank
operators. -/
def RankLogicCorollary : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D), Tractable Γ → ∃ φ : Formula Γ.vocabulary Empty,
    ∀ (V : Type) [Fintype V] (I : Instance Γ V), φ.Holds (structureOf I) Empty.elim ↔ HasSolution I

end TractableCSP
