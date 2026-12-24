import TwoWeak.Background.Mean
import TwoWeak.Circuits.Qubits
import Shared.Quantum.Queries.Basic

/-! # What the access models have in common

Their oracles are unitary and continuous, and their means are invariant. The finite groups get the discrete topology. -/

noncomputable section
namespace TwoWeak
open Equiv Matrix Shared.Quantum
variable {Name G : Type} {n ℓ : ℕ}

def Access.HasUnitaryOracles (A : Access Name G) : Prop := ∀ g a, IsUnitary (A.oracle g a)

theorem hasUnitaryOracles_functionAccess (n ℓ : ℕ) : (functionAccess n ℓ).HasUnitaryOracles :=
  fun _ _ => isUnitary_onQubits (isUnitary_standardOracle _)

theorem hasUnitaryOracles_permutationAccess : ∀ sides n, (permutationAccess sides n).HasUnitaryOracles
  | .forwardOnly, _, _, _ => isUnitary_onQubits (isUnitary_standardOracle _)
  | .twoSided, _, _, _ => isUnitary_onQubits (isUnitary_standardOracle _)

theorem Form.isUnitary_of {ι : Type} [Fintype ι] [DecidableEq ι] {U : Op ι} (h : IsUnitary U) (form : Form) :
    IsUnitary (form.of U) := by
  have mem := isUnitary_iff_mem.1 h
  refine isUnitary_iff_mem.2 ?_
  cases form
  exacts [mem, Unitary.star_mem mem, map_star_mem_unitaryGroup_iff.2 mem, transpose_mem_unitaryGroup_iff.2 mem]

theorem hasUnitaryOracles_unitaryAccess (S : Set UnitaryOracle) (n : ℕ) : (unitaryAccess S n).HasUnitaryOracles :=
  fun U _ => isUnitary_onQubits <| isIsometry_controlled fun _ => by
    split_ifs
    exacts [Form.isUnitary_of (isUnitary_iff_mem.2 U.2) _, isUnitary_one]

/-- All that the argument with scores needs to know about the oracles and the uniform distribution. -/
structure Access.IsLawful [Group G] [TopologicalSpace G] (A : Access Name G) : Prop where
  unitary : A.HasUnitaryOracles
  continuous : ∀ a, Continuous fun g => A.oracle g a
  mean : IsInvariantMean A.mean

instance : TopologicalSpace (Perm (Block n)) := ⊥
instance : DiscreteTopology (Perm (Block n)) := ⟨rfl⟩

theorem permutationAccess_mean (sides : Sides) (n : ℕ) : (permutationAccess sides n).mean = (unif _).ex := by cases sides <;> rfl

theorem isLawful_permutationAccess (sides : Sides) (n : ℕ) : (permutationAccess sides n).IsLawful :=
  ⟨hasUnitaryOracles_permutationAccess sides n, fun _ => continuous_of_discreteTopology,
    permutationAccess_mean sides n ▸ isInvariantMean_unif⟩

/-- The functions under XOR, with the operation written as a product. -/
abbrev FunctionGroup (n ℓ : ℕ) : Type := Multiplicative (Block n → Block ℓ)

/-- This is `functionAccess`, by definition. -/
@[reducible] def functionGroupAccess (n ℓ : ℕ) : Access Unit (FunctionGroup n ℓ) :=
  ⟨fun _ => n + ℓ, fun f _ => onQubits (standardOracle f.toAdd), (unif _).ex⟩

theorem isLawful_functionGroupAccess (n ℓ : ℕ) : (functionGroupAccess n ℓ).IsLawful :=
  ⟨hasUnitaryOracles_functionAccess n ℓ, fun _ => continuous_of_discreteTopology, isInvariantMean_unif⟩

end TwoWeak
