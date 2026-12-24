import Mathlib
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Complexity.Definitions.PolyTime
import Shared.Probability.Fourier.Definitions

/-!
# Definitions

Semidefinite formulations, psd rank, the polytopes of the paper, and semidefinite relaxations. Affine maps and
subspaces, convex hulls, positive semidefinite (psd) matrices and simple graphs are Mathlib's. The shared library
supplies matchings as sets of edges, multigraphs and their expansion, the degree of a function on the cube, and Turing
machines. -/

noncomputable section

namespace MatchingSDP

open Finset Classical
open SimpleGraph (completeGraph)

/-! ## Semidefinite formulations and psd rank -/

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The feasible region of a semidefinite program: the symmetric psd matrices in an affine subspace. -/
def IsSpectrahedron {m : Type} (S : Set (Matrix m m ℝ)) : Prop :=
  ∃ L : AffineSubspace ℝ (Matrix m m ℝ), S = {Y ∈ L | Y.PosSemidef}

/-- `K` has a *semidefinite extended formulation of size `r`*: it is an affine image of the feasible region of a
semidefinite program in an `r × r` matrix. -/
def HasFormulation (K : Set E) (r : ℕ) : Prop :=
  ∃ (S : Set (Matrix (Fin r) (Fin r) ℝ)) (ψ : Matrix (Fin r) (Fin r) ℝ →ᵃ[ℝ] E), IsSpectrahedron S ∧ K = ψ '' S

/-- `K` has a *linear extended formulation of size `r`*: it is an affine image of the nonnegative solutions of some
linear equations in `r` variables. -/
def HasLinearFormulation (K : Set E) (r : ℕ) : Prop :=
  ∃ (L : AffineSubspace ℝ (Fin r → ℝ)) (ψ : (Fin r → ℝ) →ᵃ[ℝ] E), K = ψ '' {y ∈ L | ∀ i, 0 ≤ y i}

/-- The semidefinite extension complexity of `K` is at least `s`: every formulation has at least that size. -/
def NeedsSize (K : Set E) (s : ℝ) : Prop := ∀ r, HasFormulation K r → s ≤ r

end

/-- `S i j = tr (A i * B j)` for some psd matrices of order `r`. -/
def HasPsdFactorization {ι κ : Type*} (S : Matrix ι κ ℝ) (r : ℕ) : Prop :=
  ∃ (A : ι → Matrix (Fin r) (Fin r) ℝ) (B : κ → Matrix (Fin r) (Fin r) ℝ),
    (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, S i j = (A i * B j).trace

/-- The psd rank of `S` is at least `s`. -/
def PsdRankAtLeast {ι κ : Type*} (S : Matrix ι κ ℝ) (s : ℝ) : Prop := ∀ r, HasPsdFactorization S r → s ≤ r

/-! ## Polytopes

An edge is an unordered pair of vertices, so a vector with a coordinate for each edge is a function `Sym2 V → ℝ`.
A polytope of a graph is zero in the coordinates of the pairs that are not its edges. -/

section
variable {ι V : Type}

/-- The incidence vector of a set. -/
def incidence (S : Set ι) : ι → ℝ := S.indicator 1

/-- The convex hull of the incidence vectors of a family of sets. -/
def polytope (family : Set (Set ι)) : Set (ι → ℝ) := convexHull ℝ (incidence '' family)

/-- `δ(U)`, the edges of the complete graph with exactly one endpoint in `U`. -/
def cut [Fintype V] (U : Finset V) : Finset (Sym2 V) := {e | ∃ u ∈ U, ∃ v ∉ U, e = s(u, v)}

/-- `PM(Γ)`. -/
def perfectMatchingPolytope (Γ : SimpleGraph V) : Set (Sym2 V → ℝ) := polytope {M | Γ.IsPerfectMatching M}

/-- `MATCH(Γ)`. -/
def matchingPolytope (Γ : SimpleGraph V) : Set (Sym2 V → ℝ) := polytope {M | Γ.IsMatching M}

/-- `STAB(G)`. -/
def stableSetPolytope (G : SimpleGraph V) : Set (V → ℝ) := polytope {S | G.IsIndepSet S}

/-- `TSPₙ`. -/
def travelingSalesmanPolytope (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  polytope {T | ∃ (v : Fin n) (p : (completeGraph (Fin n)).Walk v v), p.IsHamiltonianCycle ∧ T = p.edgeSet}

/-- `CUTₙ`. -/
def cutPolytope (n : ℕ) : Set (Sym2 (Fin n) → ℝ) := polytope {C | ∃ U : Finset (Fin n), C = cut U}

/-- `CORₙ`. If `x` is the incidence vector of `U`, then `x xᵀ` is that of `U × U`. -/
def correlationPolytope (n : ℕ) : Set (Fin n × Fin n → ℝ) := polytope {S | ∃ U : Set (Fin n), S = U ×ˢ U}

/-! ## The slack matrix and the hard graphs -/

/-- The matrix `|δ(U) ∩ M| - 1 + ε`, with a row for each odd set `U` and a column for each perfect matching `M` of `Γ`.
For `ε = 0` it is the slack matrix of Edmonds' odd-set inequalities. -/
def slackMatrix [Fintype V] (Γ : SimpleGraph V) (ε : ℝ) :
    Matrix {U : Finset V // Odd #U} {M // Γ.IsPerfectMatching M} ℝ :=
  .of fun U M => (#{e ∈ cut U.1 | e ∈ M.1} : ℝ) - 1 + ε

/-- Every node of `G` is replaced by a gadget of `size` vertices. Two vertices are adjacent if they lie in the same
gadget or in the gadgets of adjacent nodes. The paper's `Γ(G, L)` has `size = d + 2L`. -/
def gadgetGraph {E : Type} (G : Multigraph V E) (size : ℕ) : SimpleGraph (V × Fin size) :=
  .fromRel fun a b => a.1 = b.1 ∨ ∃ e, G.tail e = a.1 ∧ G.head e = b.1

/-- A Turing machine that is given `n` in unary prints the adjacency matrix of `Γ n`, using `O(log n)` work space. -/
def ComputableInLogSpace (Γ : ∀ n, SimpleGraph (Fin n)) : Prop :=
  Complexity.LogSpace fun (n : ℕ) (u v : Fin n) => decide ((Γ n).Adj u v)

/-! ## Pseudo-expectations and pattern matrices -/

/-- A linear functional on the real functions on the cube that imitates an average as far as the squares of
polynomials of degree `k` can tell. (In the sum-of-squares hierarchy it is said to have degree `2k`.) -/
structure IsPseudoExpectation [Fintype ι] (pE : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) : Prop where
  map_one : pE 1 = 1
  sq_nonneg : ∀ g, Cube.DegreeLE g k → 0 ≤ pE (g ^ 2)

/-- A row has a table of `L` bits for each variable of `f`, and a column points to one bit in each table. -/
def patternMatrix {v : ℕ} (f : (Fin v → Bool) → ℝ) (L : ℕ) : Matrix (Fin v → Fin L → Bool) (Fin v → Fin L) ℝ :=
  .of fun x t => f fun u => x u (t u)

end

/-! ## Constraint satisfaction -/

/-- A condition on the truth values of three literals. -/
abbrev Predicate := (Fin 3 → Bool) → Bool

/-- The predicate of Max-3XOR. -/
def xor3 : Predicate := fun b => b 0 ^^ b 1 ^^ b 2

/-- The predicate of Max-3SAT. -/
def or3 : Predicate := fun b => b 0 || b 1 || b 2

/-- A constraint has three literals on distinct variables. Literal `i` says that `x (var i) = sign i`. -/
structure Constraint (n : ℕ) where
  var : Fin 3 ↪ Fin n
  sign : Fin 3 → Bool

/-- An instance on `n` Boolean variables. A constraint may occur more than once. -/
abbrev Instance (n : ℕ) := List (Constraint n)

/-- The nonempty instances in which no two constraints have the same three variables, so that none is repeated. -/
def simpleInstances (n : ℕ) : Set (Instance n) :=
  {I | I ≠ [] ∧ I.Pairwise fun C D => Set.range C.var ≠ Set.range D.var}

/-- `I(x)`, the fraction of the constraints whose literals satisfy `P` at `x`. It is 0 for the empty instance. -/
def value {n : ℕ} (P : Predicate) (I : Instance n) (x : Fin n → Bool) : ℝ :=
  (I.countP fun C => P fun i => x (C.var i) == C.sign i : ℕ) / I.length

/-- A *semidefinite relaxation of size `r`* of Max-`P` on `n` variables, in the sense of Lee, Raghavendra and Steurer.
The feasible region is written once for `n`, and the instance enters only through the objective. An objective for
every list is no restriction, since the average of the objectives of its constraints will do. -/
structure Relaxation (P : Predicate) (n r : ℕ) where
  feasible : Set (Matrix (Fin r) (Fin r) ℝ)
  /-- The matrix `Yₓ` that stands for an assignment. -/
  point : (Fin n → Bool) → Matrix (Fin r) (Fin r) ℝ
  /-- The affine function `w_I`. -/
  objective : Instance n → Matrix (Fin r) (Fin r) ℝ →ᵃ[ℝ] ℝ
  isSpectrahedron : IsSpectrahedron feasible
  point_mem : ∀ x, point x ∈ feasible
  objective_point : ∀ I x, objective I (point x) = value P I x

variable {P : Predicate} {n r : ℕ}

/-- A `(c, s)`-approximation on some instances: the relaxation has value at most `c` on each of them whose optimum is at
most `s`. -/
def Relaxation.Achieves (R : Relaxation P n r) (instances : Set (Instance n)) (c s : ℝ) : Prop :=
  ∀ I ∈ instances, (∀ x, value P I x ≤ s) → ∀ Y ∈ R.feasible, R.objective I Y ≤ c

/-- The approximation ratio `α` on some instances: the optimum of each is at least `α` times the value of the
relaxation. -/
def Relaxation.HasRatio (R : Relaxation P n r) (instances : Set (Instance n)) (α : ℝ) : Prop :=
  ∀ I ∈ instances, ∀ Y ∈ R.feasible, ∃ x, α * R.objective I Y ≤ value P I x

end MatchingSDP
