import TwoWeak.Adaptive.ManyFactors
import TwoWeak.Adaptive.Oracles
import TwoWeak.Statements.Adaptive

/-!
# Permutations and functions

The in-place oracle is a representation of the symmetric group, and the standard oracle is a representation of the group of
functions under XOR. So Theorem 1.1(a) and (b) are cases of the theorem for groups.
-/

noncomputable section
namespace TwoWeak
open Equiv Matrix Shared.Quantum
variable {G : Type} [Group G] (V Y : Type) [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The in-place oracle, as a representation. -/
def inPlace : UnitaryRep (Perm V) V := .ofMulAction (Perm V) V

/-- The standard oracle, as a representation. -/
def standard : UnitaryRep (Multiplicative (V → Y)) (V × Y) where
  toFun f := standardOracle f.toAdd
  map_one' := Eq.trans (congrArg basisMap (funext fun p => by simp)) basisMap_id
  map_mul' f f' := ((standardOracle_mul f.toAdd f'.toAdd).trans (congrArg standardOracle (add_comm _ _))).symm
  map_inv' f := (conjTranspose_basisMap (ι := V × Y) (κ := V × Y)
    ⟨fun p => (p.1, p.2 + f.toAdd p.1), fun p => (p.1, p.2 + -f.toAdd p.1), fun p => by simp, fun p => by simp⟩).symm

variable {V}

/-- A representation by permutation matrices is real, and its columns add up to one. -/
theorem isSelfContained_of_basisMap [Nonempty V] {σ : UnitaryRep G V} (permutes : ∀ g, ∃ f, σ g = basisMap f) :
    IsSelfContained σ := by
  choose f hf using permutes
  obtain ⟨x⟩ := ‹Nonempty V›
  have column := Submodule.sum_mem (coefficients σ) (t := .univ) fun y _ => entry_mem_coefficients σ y x
  refine ⟨mem_coefficients_congr column fun g => ?_, fun i j => mem_coefficients_congr (entry_mem_coefficients σ i j) fun g => ?_⟩
  · simp [hf, basisMap_apply, Finset.sum_apply]
  · rw [hf, basisMap_apply]
    split_ifs <;> simp

/-- **Theorem 1.1(a).** -/
theorem two_weak_permutations : TwoWeakPermutations := by
  intro V _ _ μ₁ μ₂ Q ε secure₁ secure₂ D
  have : Nonempty V := D.start_isState.nonempty.map fun p => p.1.elim id id
  exact (cascade_looksLike (σ := inPlace V) isDesign_unif (isSelfContained_of_basisMap fun _ => ⟨_, rfl⟩)
    secure₁ secure₂).nine_mul_sqrt (by simp) D

/-- **Theorem 1.1(b).** Every function is its own inverse, so the cascade is the XOR. -/
theorem two_weak_functions : TwoWeakFunctions := by
  intro V _ _ ℓ μ₁ μ₂ Q ε secure₁ secure₂ D
  have : Nonempty V := D.start_isState.nonempty.map fun p => p.1.1
  have secure := cascade_looksLike (G := Multiplicative (V → Block ℓ)) (σ := standard V (Block ℓ)) (μ₁ := μ₁) (μ₂ := μ₂)
    isDesign_unif (isSelfContained_of_basisMap fun _ => ⟨_, rfl⟩) secure₁ secure₂
  exact (secure.nine_mul_sqrt fun c => (Law.ex_const _ c).trans (Law.ex_const _ c).symm).of_implements
    (implements_left (.oracle fun f => withInverse (standard V (Block ℓ) f))) (Nat.one_mul Q).le D

/-- Corollary 4.6 for the in-place oracle. -/
theorem many_weak_permutations : ManyWeakPermutations := by
  intro V _ _ μ Q m ε secure D
  have : Nonempty V := D.start_isState.nonempty.map fun p => p.1.elim id id
  exact cascade_power_looksLike (σ := inPlace V) isDesign_unif secure (isSelfContained_of_basisMap fun _ => ⟨_, rfl⟩) m D

/-- Each standard query costs two queries in place. -/
theorem cascade_resists_standard_queries : CascadeResistsStandardQueries := fun n μ₁ μ₂ Q ε secure₁ secure₂ =>
  LooksLike.of_implements (E := (cascade μ₁ μ₂).ex) (E' := (unif _).ex) (two_weak_permutations _ μ₁ μ₂ Q ε secure₁ secure₂)
    (implements_standard_of_inPlace (Block n)) (Nat.mul_div_le Q 2)

end TwoWeak
