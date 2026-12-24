import Mathlib
import Shared.Cryptography.Definitions.Queries

/-!
# Definitions

Throughout, `𝔽` is `ℝ` or `ℂ` (this is what `RCLike 𝔽` says), and `Fin k → 𝔽` is the space `𝔽ᵏ`. Where lengths and
angles matter, it is written `EuclideanSpace 𝔽 (Fin k)`.
-/

noncomputable section

namespace RealLDC

open Finset MeasureTheory
open Cryptography (QueryAlg)

/-! ## Local decoding -/

/-- A randomized algorithm that reads at most `q` entries of a word in `𝔽ⁿ` and outputs a symbol.

Its random choices come from any probability space. Once they are fixed it is a decision tree (`QueryAlg`), which
branches on the exact value of each entry that it reads. So it may be adaptive, and its next query and its output are
arbitrary functions of the entries read so far. -/
structure Decoder (𝔽 : Type) (n q : ℕ) where
  Ω : Type
  [events : MeasurableSpace Ω]
  coins : Measure Ω
  [isProbability : IsProbabilityMeasure coins]
  tree : Ω → QueryAlg (Fin n) 𝔽 𝔽
  atMost : ∀ ω, (tree ω).AtMost q

attribute [instance] Decoder.events Decoder.isProbability

variable {𝔽 : Type} [RCLike 𝔽] {k n q : ℕ}

/-- On the word `w`, the decoder outputs `y` with probability at least `ε`: it does so throughout an event of that
probability. This is the usual notion whenever the set of successful choices is measurable, and we need not ask that it
be. (The outer measure of that set would not do, since it would let a decoder guess a real number.) -/
def Decoder.Outputs (A : Decoder 𝔽 n q) (w : Fin n → 𝔽) (y : 𝔽) (ε : ℝ) : Prop :=
  ∃ s, MeasurableSet s ∧ ε ≤ A.coins.real s ∧ ∀ ω ∈ s, (A.tree ω).run w = y

/-- **Definition 1.1.** The linear map `C` is a `(q, ρ)`-locally decodable code: each symbol of the message is recovered
exactly, with some fixed positive probability, from `q` entries of any word that differs from the codeword in at most
`ρ n` positions. The probability may depend on the code. The paper's condition `0 < ρ ≤ 1` is left to the statements that
need it. -/
def IsLocallyDecodable (q : ℕ) (ρ : ℝ) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) : Prop :=
  ∃ ε > 0, ∃ A : Fin k → Decoder 𝔽 n q,
    ∀ x j w, hammingDist w (C x) ≤ ρ * n → (A j).Outputs w (x j) ε

/-- The subspace `C` is a `(q, ρ)`-locally correctable code: the same, for each symbol of the codeword. -/
def IsLocallyCorrectable (q : ℕ) (ρ : ℝ) (C : Submodule 𝔽 (Fin n → 𝔽)) : Prop :=
  ∃ ε > 0, ∃ A : Fin n → Decoder 𝔽 n q,
    ∀ c ∈ C, ∀ v w, hammingDist w c ≤ ρ * n → (A v).Outputs w (c v) ε

/-! ## Matching vectors -/

/-- A matching vector family of size `k` in `ℤ_m^d`. -/
def IsMatchingVectorFamily {m d : ℕ} (u u' : Fin k → Fin d → ZMod m) : Prop :=
  ∀ i j, u i ⬝ᵥ u' j = 0 ↔ i = j

/-! ## What the proof uses of a code (Section 4) -/

/-- The set `σ` of positions decodes the symbol `j`: the basis vector `e_j` is in the span of its vectors. -/
def Decodes {V : Type} (a : V → Fin k → 𝔽) (σ : Finset V) (j : Fin k) : Prop :=
  Pi.single j 1 ∈ Submodule.span 𝔽 (a '' σ)

/-- **Definition 4.2.** The vectors `a v` have `(q, γ)`-matchings: each symbol is decoded by at least `γ |V|` disjoint
sets of size at most `q`. -/
def HasMatchings {V : Type} [Fintype V] (q : ℕ) (γ : ℝ) (a : V → Fin k → 𝔽) : Prop :=
  ∀ j, ∃ M : Finset (Finset V), γ * Fintype.card V ≤ #M ∧
    (M : Set (Finset V)).Pairwise Disjoint ∧ ∀ σ ∈ M, #σ ≤ q ∧ Decodes a σ j

/-- The setting of **Theorem 4.1.** A hypergraph with vertex set `V` and edge set `E`, in which edges may be repeated,
has a subspace of `𝔽ᵏ` at each vertex and a unit vector, its *target*, on each edge. The subspaces of an edge span its
target, and the targets at a vertex are nearly orthogonal. (So no edge is empty.) A code has `D = 1` and `μ = 0`. -/
structure TargetHypergraph (𝔽 : Type) [RCLike 𝔽] (V E : Type) (k q D : ℕ) (μ : ℝ) where
  vertices : E → Finset V
  space : V → Submodule 𝔽 (EuclideanSpace 𝔽 (Fin k))
  target : E → EuclideanSpace 𝔽 (Fin k)
  card_vertices_le : ∀ σ, #(vertices σ) ≤ q
  finrank_space_le : ∀ v, Module.finrank 𝔽 (space v) ≤ D
  norm_target : ∀ σ, ‖target σ‖ = 1
  target_mem : ∀ σ, target σ ∈ ⨆ v ∈ vertices σ, space v
  norm_inner_le : ∀ σ τ v, σ ≠ τ → v ∈ vertices σ → v ∈ vertices τ → ‖inner 𝔽 (target σ) (target τ)‖ ≤ μ

end RealLDC
