import Mathlib
import Shared.Complexity.Definitions.ArithCircuit
import Shared.Complexity.Definitions.WordMachine
import Shared.LinearAlgebra.Definitions.Tensors

/-!
# Definitions

The paper has two measures of cost. *Time* is the number of steps of a word RAM with words of `O(log n)` bits: one program serves
all inputs, and it pays for everything. *Arithmetic operations* are the gates of a circuit, one circuit for each size.
Both models and the exponent of matrix multiplication come from the shared library. The only model defined here is that of
straight-line programs which call a black box for matrix products, and only the statement `BlackBox` uses it.

Graphs and their cliques, matrices and polynomials are Mathlib's. The entries of a matrix `A` are passed to a circuit as the single
family `A.vec`, where `A.vec (j, i) = A i j`.
-/

noncomputable section

namespace CliqueCounting

open Complexity Complexity.WordRAM Filter Finset

/-- The exponent of matrix multiplication over `ℚ`. The shared library defines it by tensor rank; by `ExponentByCircuits` it is
also the infimum of the exponents of arithmetic circuits. -/
def ω : ℝ := Shared.matMulExponent ℚ

/-- `T(n) = O(n ^ α)`. -/
def IsBigOPow (T : ℕ → ℝ) (α : ℝ) : Prop := T =O[atTop] fun n => (n : ℝ) ^ α

/-! ## Time -/

section
open scoped Classical

/-- A graph as an input: the number of its vertices, and then its adjacency matrix row by row, one entry to a word. -/
def graphInput {n : ℕ} (G : SimpleGraph (Fin n)) : List ℕ :=
  n :: (List.ofFn fun u => List.ofFn fun v => G.adjMatrix ℕ u v).flatten

/-- A deterministic algorithm prints `answer n G` for every graph `G` on `n` vertices, in time `O(n ^ α)`. -/
def InTime (answer : ∀ n, SimpleGraph (Fin n) → ℕ) (α : ℝ) : Prop :=
  ∃ (M : Machine) (T : ℕ → ℕ), IsBigOPow (fun n => T n) α ∧ ∀ n G, M.Outputs (graphInput G) [answer n G] (T n)

/-- The `k`-cliques of a graph can be counted in time `O(n ^ α)`. -/
def CountsCliques (k : ℕ) (α : ℝ) : Prop := InTime (fun _ G => #(G.cliqueFinset k)) α

/-- Whether a graph has a `k`-clique can be decided in time `O(n ^ α)`. -/
def DetectsCliques (k : ℕ) (α : ℝ) : Prop := InTime (fun _ G => if G.CliqueFree k then 0 else 1) α

end

/-- **The `k`-clique hypothesis**, which is usually asserted for every `k ≥ 3`: detecting a `k`-clique requires time
`n ^ (ω k / 3 - o(1))`. Only deterministic algorithms are excluded here, which makes the hypothesis harder to refute. -/
def CliqueHypothesis (k : ℕ) : Prop := ∀ α : ℝ, α < ω * k / 3 → ¬ DetectsCliques k α

/-- **The weaker form** of the hypothesis for all `k`: there is no `c < ω / 3` such that time `O(n ^ (c k))` is sufficient for all
large `k`. -/
def WeakCliqueHypothesis : Prop := ¬ ∃ c : ℝ, c < ω / 3 ∧ ∀ᶠ k : ℕ in atTop, DetectsCliques k (c * k)

/-! ## Arithmetic operations -/

/-- Two vertices of the complete `k`-partite graph with parts of size `n`. The vertex `(i, a)` is the vertex `a` of the part `i`. -/
abbrev VertexPair (k n : ℕ) := (Fin k × Fin n) × (Fin k × Fin n)

/-- **The `k`-clique sum** (1.1): over all choices of one vertex from each part, the product of the weights of the edges between
them. The weight of an edge is read with the earlier part first, and the other values of `e` play no role. -/
def cliqueSum {R : Type} [CommRing R] {k n : ℕ} (e : VertexPair k n → R) : R :=
  ∑ a : Fin k → Fin n, ∏ i, ∏ j > i, e ((i, a i), (j, a j))

/-- Two `N × N` matrices over `F` can be multiplied with `O(N ^ τ)` arithmetic operations. -/
def MultipliesMatrices (F : Type) [Field F] (τ : ℝ) : Prop :=
  ∃ C : ∀ N, ArithCircuit F (Fin N × Fin N ⊕ Fin N × Fin N) (Fin N × Fin N), IsBigOPow (fun N => (C N).size) τ ∧
    ∀ N (A B : Matrix (Fin N) (Fin N) F), (C N).eval (Sum.elim A.vec B.vec) = (A * B).vec

/-- The `k`-clique sum over `F`, with parts of size `n`, can be computed with `O(n ^ α)` arithmetic operations. As in
`MultipliesMatrices`, the circuits give the right values on inputs from `F`. If `F` is finite, that is less than computing the
polynomial. -/
def SumsCliques (F : Type) [Field F] (k : ℕ) (α : ℝ) : Prop :=
  ∃ C : ∀ n, ArithCircuit F (VertexPair k n) Unit, IsBigOPow (fun n => (C n).size) α ∧
    ∀ n (e : VertexPair k n → F), (C n).eval e () = cliqueSum e

/-! ## Matrix multiplication as a black box -/

/-- `Computes S s calls T`: a straight-line program that is given the elements `S` of a ring ends up knowing the elements `T`. It
makes `s` arithmetic operations of its own, and for each `N` in the list `calls` it has two `N × N` matrices multiplied for it. -/
inductive Computes {R : Type} [CommRing R] (S : Set R) : ℕ → List ℕ → Set R → Prop
  | start : Computes S 0 [] S
  | op {s calls T} {a b : R} (o : ArithOp) : Computes S s calls T → a ∈ T → b ∈ T →
      Computes S (s + 1) calls (insert (o.eval a b) T)
  | call {s calls T N} {A B : Matrix (Fin N) (Fin N) R} : Computes S s calls T → Set.range A.vec ⊆ T → Set.range B.vec ⊆ T →
      Computes S s (N :: calls) (T ∪ Set.range (A * B).vec)

open MvPolynomial in
/-- Such a program computes the `k`-clique sum from the weights and integer constants. It does so as a polynomial in the weights,
and so over all fields at once. -/
def ReducesToProducts (k n s : ℕ) (calls : List ℕ) : Prop :=
  ∃ T : Set (MvPolynomial (VertexPair k n) ℤ), Computes (Set.range X ∪ Set.range C) s calls T ∧ cliqueSum X ∈ T

end CliqueCounting
