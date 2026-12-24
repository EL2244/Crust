import TriangleKeys.Definitions.Algorithms

/-! # Worst-case problems, and the exponents of matrix multiplication (Sections 7 and 9.2) -/

noncomputable section
namespace TriangleKeys
open Filter

/-- Hardness is assumed, and security is proved, either at infinitely many sizes or at all large sizes. -/
inductive Sizes
  | infinitelyMany
  | allLarge

def Sizes.Satisfy : Sizes → (ℕ → Prop) → Prop
  | infinitelyMany, p => ∃ᶠ n in atTop, p n
  | allLarge, p => ∀ᶠ n in atTop, p n

/-- On every input, `A` gives the right answer with probability at least 2/3. -/
def Solves {X Y : Type} (A : X → Law Y) (answer : X → Y) : Prop := ∀ x, 2 / 3 ≤ (A x).pr (· = answer x)

variable {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)]

/-- An algorithm of cost `n ^ τ` solves the problem at all large sizes. -/
def Solvable (m : Model) (τ : ℝ) (problem : ∀ n, X n → Y n) : Prop :=
  ∃ A : ∀ n, X n → Law (Y n), HasCost m (· ^ τ) A ∧ ∀ᶠ n in atTop, Solves (A n) (problem n)

/-- The problem *needs* cost `n ^ τ`: every algorithm of this cost fails to solve it, at the given sizes. -/
def Needs (m : Model) (sizes : Sizes) (τ : ℝ) (problem : ∀ n, X n → Y n) : Prop :=
  ∀ A : ∀ n, X n → Law (Y n), HasCost m (· ^ τ) A → sizes.Satisfy fun n => ¬Solves (A n) (problem n)

/-! ## Cliques -/

/-- A graph is written as its adjacency matrix. -/
instance {n : ℕ} : Written (SimpleGraph (Fin n)) := .via SimpleGraph.Adj

/-- The problem of detecting a `k`-clique in a graph on `n` vertices. Triangles are the case `k = 3`. -/
def HasClique (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop := ∃ s, G.IsNClique k s

/-! ## Matrix products over the field with two elements -/

/-- The problem of multiplying an `r × s` matrix by an `s × s` matrix. -/
def matrixProduct (r s : ℕ) (p : Matrix (Fin r) (Fin s) F2 × Matrix (Fin s) (Fin s) F2) : Matrix (Fin r) (Fin s) F2 :=
  p.1 * p.2

/-- The exponent of square products, for randomized algorithms of any kind in the model. -/
def ω (m : Model) : ℝ := sInf {w | Solvable m w fun s => matrixProduct s s}

/-- The exponent of the flat products that the parties compute. -/
def ω' (m : Model) : ℝ := sInf {w | Solvable m w fun s => matrixProduct ⌈√s⌉₊ s}

end TriangleKeys
