import Mathlib
import Shared.Algebra.Codes.Defs

/-!
# Definitions

Everything that `Statements.lean` mentions, apart from textbook notions. A `LinearCode F Ω` is a subspace of `Ω → F`,
and `reedSolomon α k` consists of the values at the points `α` of the polynomials of degree less than `k`. So
`reedSolomon id k` is the space of functions `F → F` of degree less than `k`. A product of codes is their product as
subspaces of the algebra `Ω → F`: the span of the coordinatewise products of one word from each. The parts of a
hypergraph are numbered from `0`.
-/

noncomputable section

namespace Tanner
open Finset LinearCode
open scoped MatrixGroups OnePoint

variable {F Ω G : Type} [Field F] [Group G] {s : ℕ}

/-! ## Codes -/

/-- A **Tanner code**. The positions around the vertex `v` are listed by `around v`, and the symbols there must form a
word of `localCode v`. -/
def tannerCode {V T : Type} (around : V → T → Ω) (localCode : V → LinearCode F T) : LinearCode F Ω where
  carrier := {f | ∀ v, (fun t => f (around v t)) ∈ localCode v}
  zero_mem' v := (localCode v).zero_mem
  add_mem' hf hg v := (localCode v).add_mem (hf v) (hg v)
  smul_mem' c _ hf v := (localCode v).smul_mem c (hf v)

open Classical in
/-- Every nonzero codeword is nonzero in at least a fraction `δ` of the positions. -/
def RelDistanceAtLeast [Fintype Ω] (C : LinearCode F Ω) (δ : ℝ) : Prop := C.DistanceAtLeast (δ * Fintype.card Ω)

/-- The codewords take all possible values on the set `S` of positions. -/
def TakesAllValues (C : LinearCode F Ω) (S : Set Ω) : Prop := ∀ φ : Ω → F, ∃ f ∈ C, ∀ ω ∈ S, f ω = φ ω

/-- **Hereditary rate** (Definition 5.2): the restriction to every set `S` has dimension at least `γ |S|`. -/
def HasHereditaryRate (C : LinearCode F Ω) (γ : ℝ) : Prop :=
  ∀ S : Finset Ω, γ * #S ≤ (C.restrict (Subtype.val : S → Ω)).dim

/-- A **low-density parity-check code**: some parity-check matrix has at most `w` nonzero entries in each row and in
each column. -/
def IsLowDensity [Fintype Ω] (C : LinearCode F Ω) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) Ω F), C = ofParityCheck A ∧
    (∀ j, {ω | A j ω ≠ 0}.ncard ≤ w) ∧ ∀ ω, {j | A j ω ≠ 0}.ncard ≤ w

/-- The **Frobenius twist** of a code in characteristic two raises every coordinate to the power `2 ^ n`. -/
def frobeniusTwist (C : LinearCode F Ω) (n : ℕ) : LinearCode F Ω :=
  Submodule.span F {g | ∃ f ∈ C, g = fun ω => f ω ^ 2 ^ n}

/-! ## Hypergraphs -/

/-- A hypergraph with `s` parts and the set `Ω` of edges, in which `F` numbers the edges around each vertex. For `s = 2`
it is a bipartite graph. Unlike Mathlib's `Hypergraph`, which is a set of sets, it may have parallel edges. -/
structure Hypergraph (F : Type) (s : ℕ) (Ω : Type) where
  /-- As `t` runs through `F`, `line i ω t` runs through the edges that meet `ω` in part `i`. -/
  line : Fin s → Ω → F → Ω

namespace Hypergraph
variable (H : Hypergraph F s Ω)

/-- The code `𝒯 (d₁, …, dₛ)` (Definition 3.1): the functions of degree at most `d i` around every vertex of part `i`. -/
def code (d : Fin s → ℕ) : LinearCode F Ω :=
  tannerCode (fun v : Fin s × Ω => H.line v.1 v.2) fun v => reedSolomon id (d v.1 + 1)

/-- The **cover** keeps a counter for each part, and a step by `t` in part `i` adds `t` to the `i`th counter. -/
def cover : Hypergraph F s (Ω × (Fin s → F)) where
  line i e t := (H.line i e.1 t, e.2 + Pi.single i t)

/-- The two edges are joined by a walk. -/
def Reachable : Ω → Ω → Prop := Relation.ReflTransGen fun ω ω' => ∃ i t, H.line i ω t = ω'

def Connected : Prop := ∀ ω ω', H.Reachable ω ω'

/-- The connected component of the edge `ω₀`. -/
def component (ω₀ : Ω) : Hypergraph F s {ω // H.Reachable ω₀ ω} where
  line i ω t := ⟨H.line i ω t, ω.2.tail ⟨i, t, rfl⟩⟩

/-- The vertex of the edge `ω` in part `i`. A vertex is given by its part and the set of its edges. -/
def vertex (i : Fin s) (ω : Ω) : Fin s × Set Ω := (i, Set.range (H.line i ω))

def vertices : Set (Fin s × Set Ω) := {v | ∃ i ω, H.vertex i ω = v}

/-- The edges that have all their vertices in `S`. -/
def edgesWithin (S : Set (Fin s × Set Ω)) : Set Ω := {ω | ∀ i, H.vertex i ω ∈ S}

/-- Every vertex has `|F|` distinct edges. -/
def IsRegular : Prop := ∀ i ω, (H.line i ω).Injective

/-- The incidence graph joins each edge to its vertices. A cycle through `n` edges is a cycle of length `2 n` in it. -/
def incidenceGraph : SimpleGraph (Ω ⊕ H.vertices) :=
  .fromRel fun x y => ∃ ω v, x = .inl ω ∧ y = .inr v ∧ ω ∈ v.1.2

/-- A set that contains a fraction `γ > 0` of the vertices induces a subgraph of average degree at most `γ |F| + μ`. -/
def Expands [Fintype F] (H : Hypergraph F 2 Ω) (μ : ℝ) : Prop :=
  ∀ S ⊆ H.vertices, S.Nonempty →
    (2 * (H.edgesWithin S).ncard / S.ncard : ℝ) ≤ S.ncard / H.vertices.ncard * Fintype.card F + μ

/-- The hypergraph of a right action: the vertex of `ω` in part `i` consists of the edges `ω uᵢ (t)`. A group acts on
itself by multiplication on the right. -/
def ofAction (u : Fin s → F → G) (Ω : Type) [MulAction Gᵐᵒᵖ Ω] : Hypergraph F s Ω where
  line i ω t := MulOpposite.op (u i t) • ω

end Hypergraph

/-! ## Matrices of square zero, and the twist (Section 3.1)

Here `h` is a factorization `|F| = h₁ ⋯ hₛ`. -/

/-- `G` can be written as a group of matrices over `F` so that `U i t = 1 + t Nᵢ`, where `Nᵢ² = 0`. -/
def IsSquareZero (U : Fin s → F → G) : Prop :=
  ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) F) (N : Fin s → Matrix (Fin n) (Fin n) F),
    Function.Injective ρ ∧ (∀ i, N i * N i = 0) ∧ ∀ i t, ρ (U i t) = 1 + t • N i

/-- The **twist** `rᵢ = hᵢ₊₁ ⋯ hₛ`. -/
def twist (h : Fin s → ℕ) (i : Fin s) : ℕ := ∏ k with i < k, h k

/-- The twisted steps `uᵢ (t) = 1 + t ^ rᵢ Nᵢ`. -/
def twisted (h : Fin s → ℕ) (U : Fin s → F → G) (i : Fin s) (t : F) : G := U i (t ^ twist h i)

/-- `bᵢⱼ = 2 hᵢ₊₁ ⋯ hⱼ`, with the indices read cyclically. -/
def slope (h : Fin s → ℕ) (i j : Fin s) : ℕ :=
  if i < j then 2 * ∏ k with i < k ∧ k ≤ j, h k else 2 * ∏ k with i < k ∨ k ≤ j, h k

/-- The **offset** `oᵢ` of part `i`. -/
def offset (h : Fin s → ℕ) (i : Fin s) : ℕ := ∑ j ∈ univ.erase i, slope h i j

/-! ## The two graphs of the introduction -/

section
variable (F) {K : Type} [Field K] [Algebra F K]

open Classical in
/-- `z / y` on the projective line `K ∪ {∞}`. -/
def divide (z y : K) : OnePoint K := if y = 0 then ∞ else ↑(z / y)

/-- The code of Theorem 1.1: for every `y`, both `f (y + t)` and `f (z / (y + t ^ h))` have degree less than `k` in
`t`. -/
def projectiveLineCode (z : K) (h k : ℕ) : LinearCode F (OnePoint K) :=
  tannerCode (fun (y : K) (t : F) => ↑(y + algebraMap F K t)) (fun _ => reedSolomon id k) ⊓
    tannerCode (fun (y : K) (t : F) => divide z (y + algebraMap F K (t ^ h))) fun _ => reedSolomon id k

/-- The matrix `!![1, b; 0, 1]`. -/
abbrev SL₂.upper (b : K) : SL(2, K) := .transvection zero_ne_one b

/-- The matrix `!![1, 0; c, 1]`. -/
abbrev SL₂.lower (c : K) : SL(2, K) := .transvection one_ne_zero c

/-- The untwisted steps `!![1, t / z; 0, 1]` and `!![1, 0; t, 1]`. -/
def SL₂.steps (z : K) : Fin 2 → F → SL(2, K) :=
  ![fun t => upper (algebraMap F K t / z), fun t => lower (algebraMap F K t)]

/-- The graph whose edges are the elements of `SL₂ (K)`, with the twist `h` on its first side. -/
def SL₂.graph (z : K) (h : ℕ) : Hypergraph F 2 SL(2, K) := .ofAction (twisted (fun _ => h) (steps F z)) SL(2, K)

end

/-! ## The hypergraphs of large girth (Section 5) -/

variable (F) in
/-- The ring `F[z] / (z ^ (m + 1))`. -/
abbrev Truncated (m : ℕ) : Type := AdjoinRoot (Polynomial.X ^ (m + 1) : Polynomial F)

/-- The variable `z`. -/
def Truncated.z {m : ℕ} : Truncated F m := AdjoinRoot.root _

instance [Finite F] (m : ℕ) : Finite (Truncated F m) :=
  have := (Polynomial.monic_X_pow (R := F) (m + 1)).finite_adjoinRoot
  Module.finite_of_finite F

namespace LargeGirth
variable (m : ℕ) (θ : Fin s → F)

/-- The matrix `Z_θ` of square zero in the direction `θ`. -/
def Z {R : Type} [CommRing R] (θ : R) : Matrix (Fin 2) (Fin 2) R := !![-θ, 1; -θ ^ 2, θ]

/-- `T_θ (t) = 1 + t z Z_θ`. -/
def T (θ t : F) : SL(2, Truncated F m) :=
  ⟨1 + (t • Truncated.z : Truncated F m) • Z (algebraMap F (Truncated F m) θ), by
    generalize (t • Truncated.z : Truncated F m) = y
    simp [Matrix.det_fin_two, Z]
    ring⟩

/-- The group generated by the pairs `(T_θᵢ (t), t 1ᵢ)`. -/
def group : Subgroup (SL(2, Truncated F m) × Multiplicative (Fin s → F)) :=
  .closure {g | ∃ i t, g = (T m (θ i) t, .ofAdd (Pi.single i t))}

instance [Finite F] : Fintype (group m θ) := Fintype.ofFinite _

def steps (i : Fin s) (t : F) : group m θ :=
  ⟨(T m (θ i) t, .ofAdd (Pi.single i t)), Subgroup.subset_closure ⟨i, t, rfl⟩⟩

/-- The hypergraph `H (q, s, m)` (Definition 5.1). -/
def hypergraph : Hypergraph F s (group m θ) := .ofAction (steps m θ) (group m θ)

/-- The evaluation point `xᵢ (g) ^ (h₁ ⋯ hᵢ)` of the edge `g` at its vertex in part `i`. -/
def point (h : Fin s → ℕ) (i : Fin s) (g : group m θ) : F := g.1.2.toAdd i ^ ∏ k with k ≤ i, h k

/-- The functions that, around each vertex of part `i`, have degree at most `d i` in the evaluation point. -/
def code (h d : Fin s → ℕ) : LinearCode F (group m θ) :=
  tannerCode (fun (v : Fin s × group m θ) t => v.2 * steps m θ v.1 t) fun v =>
    reedSolomon (fun t => point m θ h v.1 (v.2 * steps m θ v.1 t)) (d v.1 + 1)

end LargeGirth

/-! ## The coset complexes of Dinur, Liu and Zhang (Section 6) -/

namespace CosetComplex
variable (F) {K : Type} [Field K] [Algebra F K] (c : Fin 3 → K)

/-- The elementary matrix `1 + t cᵢ E_{i, i+1}`, with the indices read cyclically. -/
def elementary (i : Fin 3) (t : F) : SL(3, K) := .transvection (show i ≠ i + 1 by simp) (t • c i)

/-- The group that these matrices generate. Its elements are the triangles of the complex. -/
def group : Subgroup SL(3, K) := .closure {g | ∃ i t, g = elementary F c i t}

instance [Finite K] : Fintype (group F c) := Fintype.ofFinite _

def steps (i : Fin 3) (t : F) : group F c := ⟨elementary F c i t, Subgroup.subset_closure ⟨i, t, rfl⟩⟩

/-- The hypergraph in which each triangle joins its three sides, with the twists `h²`, `h` and `1`. -/
def hypergraph (h : ℕ) : Hypergraph F 3 (group F c) := .ofAction (twisted (fun _ => h) (steps F c)) (group F c)

end CosetComplex

end Tanner
