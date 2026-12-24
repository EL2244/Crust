import Mathlib
import Shared.Algebra.Fields.Defs
import Shared.Cryptography.Definitions.Encryption
import Tanner.Definitions

/-!
# Noisy three-term equations, and the assumption

Everything that `Statements.lean` mentions, apart from standard notions and from one hypergraph, which is defined in
`Tanner.LargeGirth` and recalled below. A `Law` is a probability distribution, and `μ ≈[S, ε] ν` says that no Boolean
circuit of size `S` tells `μ` from `ν` with advantage above `ε`.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Filter Finset

/-! ## Lists of triples, and expansion -/

/-- A hypergraph whose vertices are unknowns. Each edge is a list of `k` distinct unknowns. The order within an edge
matters here and edges may repeat, whereas in Mathlib's `Hypergraph` the edges form a set of sets. -/
structure Hypergraph (k : ℕ) where
  Edge : Type
  Unknown : Type
  [finiteEdges : Fintype Edge]
  [finiteUnknowns : Fintype Unknown]
  unknown : Edge → Fin k → Unknown
  distinct : ∀ e, (unknown e).Injective

attribute [instance] Hypergraph.finiteEdges Hypergraph.finiteUnknowns

/-- A list of triples. Each will receive an equation. -/
abbrev Triples := Hypergraph 3

namespace Hypergraph
variable {k : ℕ} (H : Hypergraph k)

open Classical in
/-- The unknowns that the edges in `S` contain. -/
def unknownsOf (S : Finset H.Edge) : Finset H.Unknown := {v | ∃ e ∈ S, ∃ i, H.unknown e i = v}

open Classical in
/-- The edges that contain the unknown `v`. -/
def edgesAt (v : H.Unknown) : Finset H.Edge := {e | ∃ i, H.unknown e i = v}

/-- The number of edges. -/
def M : ℕ := Fintype.card H.Edge

/-- The number of unknowns that they contain. An unknown that is in no edge does not count. -/
def N : ℕ := #(H.unknownsOf univ)

/-- Each unknown lies in at most `D` edges. -/
def DegreeAtMost (D : ℕ) : Prop := ∀ v, #(H.edgesAt v) ≤ D

/-- Any `j ≤ R` edges together contain at least `α j` unknowns. -/
def Expands (α R : ℝ) : Prop := ∀ S : Finset H.Edge, #S ≤ R → α * #S ≤ #(H.unknownsOf S)

end Hypergraph

/-- A **`(D, R)`-expander**. What matters about the factor `1.55` is that it exceeds `3 / 2`. -/
def IsExpander (H : Triples) (D : ℕ) (R : ℝ) : Prop := H.DegreeAtMost D ∧ H.Expands 1.55 R

/-- An infinite family of `(D, R N)`-expanders. Finitely many exceptions do not matter. -/
structure AreExpanders (H : ℕ → Triples) (D : ℕ) (R : ℝ → ℝ) : Prop where
  grow : Tendsto (fun m => (H m).M) atTop atTop
  expand : ∀ᶠ m in atTop, IsExpander (H m) D (R (H m).N)

/-! ## The problem 3LIN (Definition 1.1) -/

/-- The field with `2 ^ n` elements, for `n ≥ 1`. -/
abbrev GF (n : ℕ) := GaloisField 2 n

/-- A circuit receives a field element as its coordinates in a fixed basis over the field with two elements. -/
instance (n : ℕ) : Bits (GF n) := ⟨Fin _, fun t x => (Module.finBasis F2 (GF n)).equivFun x t⟩

/-- An equation consists of three coefficients and a right-hand side. -/
abbrev Equation (K : Type) := (Fin 3 → K) × K

section
variable {K : Type} [Field K] [Finite K]

variable (K) in
/-- A uniform nonzero element. -/
def nonzero : Law K := (unif Kˣ).map Units.val

/-- With probability `η`, the value `y` is replaced by a uniform one. -/
def corrupt (η : ℝ) (y : K) : Law K := do
  let corrupted ← coin η
  let u ← unif K
  return if corrupted then u else y

/-- A noisy equation in three unknowns whose values are `x`. In 3LIN, the law `κ` of a coefficient is `nonzero K`. -/
def noisyEquation (κ : Law K) (η : ℝ) (x : Fin 3 → K) : Law (Equation K) := do
  let c ← κ.iid (Fin 3)
  let y ← corrupt η (∑ i, c i * x i)
  return (c, y)

/-- An equation with a uniform right-hand side. -/
def randomEquation (κ : Law K) : Law (Equation K) := (κ.iid (Fin 3)).prod (unif K)

/-- There is one uniform secret, and each triple receives its own noisy equation. -/
def noisyEquations (H : Triples) (κ : Law K) (η : ℝ) : Law (H.Edge → Equation K) := do
  let x ← unif (H.Unknown → K)
  Law.pi fun e => noisyEquation κ η fun i => x (H.unknown e i)

/-- Each triple receives its own equation with a uniform right-hand side. -/
def randomEquations (H : Triples) (κ : Law K) : Law (H.Edge → Equation K) := (randomEquation κ).iid H.Edge

variable [Bits K]

/-- Circuits of size `S` have advantage at most `ε`. A circuit may depend on the list `H`. -/
def LooksRandom (H : Triples) (κ : Law K) (η : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  noisyEquations H κ η ≈[S, ε] randomEquations H κ

/-- The problem is **hard** on the family `H`: circuits of polynomial size have advantage at most `1 / 4` on all but
finitely many of the lists. -/
def Hard (H : ℕ → Triples) (κ : Law K) (η : ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ m in atTop, LooksRandom (H m) κ η ((H m).M ^ c) (1 / 4)

/-- The problem is **easy** on the family `H`: some circuits of polynomial size have advantage `1 - exp (-Ω(M))`. -/
def Easy (H : ℕ → Triples) (κ : Law K) (η : ℝ) : Prop :=
  ∃ c : ℕ, ∃ a > 0, ∀ᶠ m in atTop, ¬LooksRandom (H m) κ η ((H m).M ^ c) (1 - Real.exp (-(a * (H m).M)))

end

/-! ## The two lists of the scheme (Sections 4.1 and 4.3)

The edges of the scheme's hypergraph are called blocks. The fifteen places of a block are named after the pieces of a
hexagon. Side `i` joins the corners `i` and `i + 1`, and diagonal `k` joins the corners `k` and `k + 3`. -/

def corner (i : Fin 6) : Fin 15 := ⟨i, by omega⟩
def side (i : Fin 6) : Fin 15 := ⟨6 + i, by omega⟩
def diagonal (k : Fin 3) : Fin 15 := ⟨12 + k, by omega⟩

/-- The two corners at the ends of the diagonal `k`. -/
abbrev nearEnd (k : Fin 3) : Fin 6 := ⟨k, by omega⟩
abbrev farEnd (k : Fin 3) : Fin 6 := ⟨k + 3, by omega⟩

/-- The nine lines of the hexagon: six sides and three diagonals. -/
abbrev Line := Fin 6 ⊕ Fin 3

/-- In the key, each corner has a triple with the two sides that meet there. -/
def cornerTriple (i : Fin 6) : Fin 3 → Fin 15 := ![corner i, side i, side (i - 1)]

/-- In the ciphertext, each line has a triple with the corners at its ends. -/
def lineTriple : Line → Fin 3 → Fin 15
  | .inl i => ![side i, corner i, corner (i + 1)]
  | .inr k => ![diagonal k, corner (nearEnd k), corner (farEnd k)]

/-- The list that takes from every block one triple for each `l`, in the places `pattern l`. -/
abbrev Hypergraph.triples {k : ℕ} (H : Hypergraph k) {ι : Type} [Fintype ι] (pattern : ι → Fin 3 → Fin k)
    (distinct : ∀ l, (pattern l).Injective) : Triples where
  Edge := H.Edge × ι
  Unknown := H.Unknown
  unknown p i := H.unknown p.1 (pattern p.2 i)
  distinct p := (H.distinct p.1).comp (distinct p.2)

/-- The list for the public key. The diagonals do not occur in it. -/
abbrev Hkey (H : Hypergraph 15) : Triples := H.triples cornerTriple (by decide)

/-- The list for the ciphertext. -/
abbrev Hct (H : Hypergraph 15) : Triples := H.triples lineTriple (by decide)

open Tanner.LargeGirth in
/-- The hypergraph `H (q, s, m)` of note 000203 on Tanner codes, over the field `F` with `q` elements.

Each direction `θᵢ` gives a matrix `Zᵢ = !![-θᵢ, 1; -θᵢ², θᵢ]` of square zero. The pairs `(1 + t z Zᵢ, t eᵢ)` for `t` in
`F` form a subgroup of order `q`, where `z ^ (m + 1) = 0` and `eᵢ` is a unit vector. The blocks are the elements of the
group that these `s` subgroups generate, and the unknown in place `i` of a block is its coset under the `i`th. -/
abbrev blocks {F : Type} [Field F] [Finite F] {s : ℕ} (θ : Fin s → F) (m : ℕ) : Hypergraph s where
  Edge := group m θ
  Unknown := (hypergraph m θ).vertices
  finiteUnknowns := Fintype.ofFinite _
  unknown g i := ⟨(hypergraph m θ).vertex i g, i, g, rfl⟩
  distinct _ _ _ same := congrArg (·.1.1) same

/-- The probability that none of the fifteen equations of a block is corrupted. -/
def ψ (η : ℝ) : ℝ := (1 - η) ^ 15

/-- Each unknown lies in `q = h ^ 15` blocks, where `h` is the least power of two with `h ≥ 120 / ψ`. This is the
logarithm of `q`. -/
def logq (η : ℝ) : ℕ := 15 * Nat.clog 2 ⌈120 / ψ η⌉₊

/-- The number of bits that a field element needs for decryption: the least `n` with `n ≥ 8 q log q / ψ`, which is the
paper's inequality (4.1). -/
def n₀ (η : ℝ) : ℕ := ⌈8 * logq η * 2 ^ logq η / ψ η⌉₊

/-- A choice of fifteen distinct elements of the field with `q` elements. -/
abbrev Directions (η : ℝ) := Fin 15 ↪ GF (logq η)

/-- The families of lists that the scheme uses at the noise rate `η`, with the directions `θ`. -/
def schemeLists {η : ℝ} (θ : Directions η) : Set (ℕ → Triples) :=
  {fun m => Hkey (blocks θ m), fun m => Hct (blocks θ m)}

/-! ## The hypotheses -/

/-- **Assumption 1.2** at the noise rate `η`, for at least one choice of the directions. -/
def Assumption (η : ℝ) : Prop := ∃ θ : Directions η, ∃ n ≥ n₀ η, ∀ H ∈ schemeLists θ, Hard H (nonzero (GF n)) η

/-- Given `D` and `δ > 0`, 3LIN over every large enough field is hard on every family of `(D, R δ N)`-expanders. Here
`R δ N` will be `N ^ δ` or `δ N`. -/
def HardOnExpanders (η : ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ D, ∀ δ > 0, ∀ᶠ n in atTop, ∀ H, AreExpanders H D (R δ) → Hard H (nonzero (GF n)) η

/-- This is `EncryptionExists Polynomially`, except that the three algorithms are circuits, of size polynomial in the
security parameter `k`. -/
def NonUniformEncryptionExists : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ k, Encryption (Str (p k)) (Str (s k)) F2 (Str (c k))),
    (∃ d : ℕ, ∀ k, (E k).HasSize ((k + 2) ^ d)) ∧ Polynomially fun k S ε => (E k).Correct ε ∧ (E k).Hides S ε

end LinearLength
