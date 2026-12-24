import Mathlib
import Shared.Probability.Measure.Definitions

/-!
# Random elements of groups

A random element of a finite group is a `Law`, and the uniform one is `unif`. In a compact group, probability measures take the
place of laws, and the uniform one is the Haar measure.
-/

noncomputable section
namespace TwoWeak
open MeasureTheory
variable {G : Type}

/-- A block of `n` bits, which is also a basis state of `n` qubits. The sum `x + y` of two blocks is their XOR. -/
abbrev Block (n : ℕ) : Type := Fin n → Bool

/-! ## Composing independent elements -/

/-- The cascade `g₁⁻¹ g₂` of two independent random elements. -/
def cascade [Group G] (μ₁ μ₂ : Law G) : Law G := (μ₁.prod μ₂).map fun g => g.1⁻¹ * g.2

/-- The list of `m` independent random elements, of which number `j` has the law `μ j`. -/
def factors (μ : ℕ → Law G) (m : ℕ) : Law (List G) := (Law.pi fun j : Fin m => μ j).map List.ofFn

/-- The product of `m` independent copies. -/
def power [Group G] (μ : Law G) (m : ℕ) : Law G := (factors (fun _ => μ) m).map List.prod

/-! ## Compact groups -/

/-- The Haar measure that gives the whole group the mass 1. -/
abbrev haar (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Measure G :=
  Measure.haarMeasure ⊤

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The unitary matrices are a closed and bounded set, so they form a compact group. -/
instance : CompactSpace (Matrix.unitaryGroup ι ℂ) :=
  isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
    fun _ unitary i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary unitary i j)

/-- Matrices have the topology of their entries and its Borel σ-algebra. The unitary group inherits both. -/
instance : BorelSpace (Matrix ι ι ℂ) := inferInstanceAs (BorelSpace (ι → ι → ℂ))

/-- The group of unitaries on `n` qubits. -/
abbrev Unitary (n : ℕ) : Type := Matrix.unitaryGroup (Block n) ℂ

end TwoWeak
