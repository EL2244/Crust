import Choiceless.Definitions
/-!
# The explicit systems

The systems `𝔏_c` of Definition 5.2, and the systems without labels of Section 2.1. Only the statements
`ExponentialBound`, `ExponentialBoundWithOrder` and `FindsTheTwist` mention them, and a reader who is content to know
that such systems exist can skip this file.
-/
namespace Choiceless
open scoped Classical
noncomputable section

/-! ## The grid -/

/-- The vertices are the points of `{0, …, m}³`. -/
abbrev Vertex (m : ℕ) := Fin 3 → Fin (m + 1)

variable {p m : ℕ}

/-- The next vertex in direction `i`. It is used only when `v i < m`. -/
def shift (v : Vertex m) (i : Fin 3) : Vertex m := Function.update v i (v i + 1)

/-- An edge, by its first vertex and its direction. -/
@[ext] structure Edge (m : ℕ) where
  tail : Vertex m
  dir : Fin 3
  inside : (tail dir : ℕ) < m
deriving DecidableEq, Fintype

/-- A face, by its first vertex and the two directions of its edges. -/
@[ext] structure Face (m : ℕ) where
  corner : Vertex m
  (i j : Fin 3)
  lt : i < j
  inside : (corner i : ℕ) < m ∧ (corner j : ℕ) < m
deriving DecidableEq, Fintype

def Edge.head (e : Edge m) : Vertex m := shift e.tail e.dir

/-! A cell is identified with its set of vertices. -/

def Edge.vertices (e : Edge m) : Finset (Vertex m) := {e.tail, e.head}

def Face.vertices (f : Face m) : Finset (Vertex m) :=
  {f.corner, shift f.corner f.i, shift f.corner f.j, shift (shift f.corner f.i) f.j}

/-! Chains are linear combinations of cells. -/

abbrev C₀ (p m : ℕ) := Vertex m → ZMod p
abbrev C₁ (p m : ℕ) := Edge m → ZMod p
abbrev C₂ (p m : ℕ) := Face m → ZMod p

/-- A vertex, as a 0-chain. -/
abbrev point (p : ℕ) (v : Vertex m) : C₀ p m := Pi.single v 1

def Edge.boundary (p : ℕ) (e : Edge m) : C₀ p m := point p e.head - point p e.tail

/-! ## The systems -/

/-- The set `A_σ`: a label for each face that contains the cell `σ`, and a value for each edge that contains it. -/
abbrev Local (p : ℕ) (σ : Finset (Vertex m)) :=
  ({f : Face m // σ ⊆ f.vertices} → ZMod p) × ({e : Edge m // σ ⊆ e.vertices} → ZMod p)

/-- The element `⟨σ, r, z⟩` of `A_σ`. -/
def restrict (σ : Finset (Vertex m)) (r : C₂ p m) (z : C₁ p m) : Local p σ := (fun f => r f.1, fun e => z e.1)

abbrev Unknown (p m : ℕ) := Σ e : Edge m, Local p e.vertices
abbrev Equation (p m : ℕ) := Σ v : Vertex m, Local p {v}

/-- **Definition 5.2.** The system `𝔏_c`. Its equation `⟨v, r, z⟩` is `∑ₑ (∂e)ᵥ X⟨e, r, z⟩ = (∂z - c)ᵥ`. -/
abbrev system [NeZero p] (c : C₀ p m) : LinearSystem p where
  Unknown := Unknown p m
  Equation := Equation p m
  -- An unknown occurs in an equation only if the two agree on their labels and values.
  coeff := .of fun q u => if ∃ r z, q.2 = restrict _ r z ∧ u.2 = restrict _ r z then u.1.boundary p q.1 else 0
  -- For `q = ⟨v, r, z⟩` this is `∑ₑ zₑ (∂e)ᵥ - cᵥ`.
  rhs q := ∑ e, q.2.2 e * e.1.boundary p q.1 - c q.1

/-- The system without a twist. -/
abbrev untwisted (p m : ℕ) [NeZero p] : LinearSystem p := system (0 : C₀ p m)

/-- The system with a twist at the origin. -/
abbrev twisted (p m : ℕ) [NeZero p] : LinearSystem p := system (point p (0 : Vertex m))

/-! ## The systems with an order on the cells -/

/-- The cell at which an unknown or an equation lies. -/
def place : Unknown p m ⊕ Equation p m → Edge m ⊕ Vertex m := Sum.map Sigma.fst Sigma.fst

/-- The vocabulary of linear systems, with the symbol `≤`. -/
abbrev linearWithOrder (p : ℕ) : Vocabulary := (linear p).sum FirstOrder.Language.order

/-- A system with the preorder that compares numbers given to its unknowns and equations. -/
abbrev LinearSystem.ordered (L : LinearSystem p) (number : L.Unknown ⊕ L.Equation → ℕ) :
    FinStructure (linearWithOrder p) :=
  { Elem := L.Unknown ⊕ L.Equation
    interpretation.RelMap
      | .inl R, x => L.toStructure.rel R x
      | .inr .le, x => number (x 0) ≤ number (x 1) }

/-- The system `𝔏_c`, with the preorder that compares the numbers given to the cells. -/
abbrev located [NeZero p] (number : Edge m ⊕ Vertex m → ℕ) (c : C₀ p m) : FinStructure (linearWithOrder p) :=
  (system c).ordered fun x => number (place x)

/-! ## The systems without labels -/

/-- The system (2.1) of Cai, Fürer and Immerman, over a graph in which the edge `e` has the ends `ends e`. Its equation
`⟨v, z⟩` is `∑ₑ X⟨e, zₑ⟩ = cᵥ + ∑ₑ zₑ`, with sums over the edges at `v`. -/
abbrev unlabeled {V E : Type} [Fintype V] [Fintype E] (ends : E → Finset V) (c : V → ZMod 2) : LinearSystem 2 where
  Unknown := E × ZMod 2
  Equation := Σ v : V, {e // v ∈ ends e} → ZMod 2
  coeff := .of fun q u => if ∃ h : q.1 ∈ ends u.1, q.2 ⟨u.1, h⟩ = u.2 then 1 else 0
  rhs q := c q.1 + ∑ e, q.2 e

end
end Choiceless
