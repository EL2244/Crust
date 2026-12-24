import TwoWeak.Definitions.Groups
import Shared.Quantum.Definitions.Queries

/-!
# Security against unbounded distinguishers

These are the notions of Part I. A distinguisher is a `QueryAlgorithm`: it alternates between queries and arbitrary
unitaries, and has a workspace of any finite dimension. An element `g` is queried through an oracle `O g`, such as
`inPlaceOracle π`, which is |x⟩ ↦ |π x⟩, or `standardOracle f`, which is |x, y⟩ ↦ |x, y + f x⟩.
-/

noncomputable section
namespace TwoWeak
open Matrix MeasureTheory Shared.Quantum
open scoped Kronecker
variable {G X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

/-! ## Oracles -/

/-- The direct sum `U ⊕ U⁻¹` of a unitary and its inverse. The direction of a query may be in superposition. -/
def withInverse (U : Op X) : Op (X ⊕ X) := either U Uᴴ

/-- The direct sum `1 ⊕ U ⊕ Ū`. -/
def withConjugate (U : Op X) : Op (Unit ⊕ X ⊕ X) := either 1 (either U (U.map star))

/-- The standard oracle of a permutation, in the forward direction only. -/
abbrev forwardOracle {n : ℕ} (π : Equiv.Perm (Block n)) : Op (Block n × Block n) := standardOracle π

/-! ## Finite groups -/

section Finite
variable [Finite G] [Nonempty G] (O : G → Op X) (Q : ℕ) (ε : ℝ) (μ : Law G)

/-- The advantage of `D` in telling an element drawn from `μ` from a uniform one. -/
def advantage (D : QueryAlgorithm X Bool) : ℝ :=
  |(μ.ex fun g => D.acceptance (O g)) - (unif G).ex fun g => D.acceptance (O g)|

/-- `μ` is `ε`-secure against `Q` adaptive queries. -/
def Secure : Prop := ∀ D : QueryAlgorithm X Bool, D.queries ≤ Q → advantage O μ D ≤ ε

/-- `μ` is `ε`-secure against `Q` non-adaptive queries. They are made in parallel, as one query to a tensor power of the
oracle, on an input that may be entangled with the workspace. -/
def SecureNonAdaptively : Prop := Secure (fun g => parallel Q (O g)) 1 ε μ

/-- Some distinguisher with `Q` queries has advantage at least `ε` against `μ`. -/
def Distinguishable : Prop := ∃ D : QueryAlgorithm X Bool, D.queries ≤ Q ∧ ε ≤ advantage O μ D

end Finite

/-! ## Compact groups

The same notions, with the Haar measure as the uniform distribution. A cascade is given as a function of its factors, and not by
its distribution, because in a group without a countable base multiplication need not be measurable for the product σ-algebra. The
acceptance probabilities are integrable all the same (see `Sanity`). -/

namespace Compact
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (O : G → Op X) (Q : ℕ) (ε : ℝ)

/-- The random element `g ω`, with `ω` drawn from `P`, is `ε`-secure against `Q` adaptive queries. -/
protected def Secure {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → G) : Prop :=
  ∀ D : QueryAlgorithm X Bool, D.queries ≤ Q → |(∫ ω, D.acceptance (O (g ω)) ∂P) - ∫ h, D.acceptance (O h) ∂haar G| ≤ ε

/-- An element drawn from `μ` is `ε`-secure against `Q` non-adaptive queries. For the oracle `1 ⊕ ρ ⊕ ρ̄`, this is
Definition 4.1. -/
protected def SecureNonAdaptively (μ : Measure G) : Prop := Compact.Secure (fun g => parallel Q (O g)) 1 ε μ id

end Compact

/-! ## States that depend on the oracle -/

/-- The paper's test of non-adaptivity: when the oracle `g` is relabelled to `h g`, a unitary that does not depend on `g` brings
the state `φ g` up to date. -/
def Equivariant [Group G] (φ : G → Ket H) : Prop := ∀ h, ∃ S : Op H, IsUnitary S ∧ ∀ g, φ (h * g) = S *ᵥ φ g

/-- `Q` parallel queries, on a fixed vector `ψ` of the query registers and a workspace, make the state `φ g`, up to a fixed
change of basis `T`. -/
def MadeNonAdaptively (O : G → Op X) (Q : ℕ) (φ : G → Ket H) : Prop :=
  ∃ (w : ℕ) (ψ : Ket ((Fin Q → X) × Fin w)) (T : Matrix ((Fin Q → X) × Fin w) H ℂ),
    IsIsometry T ∧ ∀ g, parallel Q (O g) ⊗ₖ (1 : Op (Fin w)) *ᵥ ψ = T *ᵥ φ g

end TwoWeak
