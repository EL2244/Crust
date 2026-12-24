import Shared.Complexity.PermGroups

/-! # Pointwise stabilizers -/

namespace AnyHardCode.Advice
open Finset PermGroups
open scoped Pointwise

variable {A Z : Type} [Group A] [MulAction A Z] {G U : Subgroup A} {S T : Finset Z}

@[simp] theorem fixing_empty : fixing G (∅ : Finset Z) = G := by simp [fixing]

theorem fixing_union [DecidableEq Z] : fixing G (S ∪ T) = fixing G S ⊓ fixing G T := by
  rw [fixing, coe_union, fixingSubgroup_union, inf_inf_distrib_left, fixing, fixing]

theorem fixing_inf (le : U ≤ G) : fixing G S ⊓ U = fixing U S := by rw [fixing, inf_right_comm, inf_of_le_right le, fixing]

theorem le_normalizer_fixing (le : U ≤ G) (invariant : Invariant U S) : U ≤ Subgroup.normalizer (fixing G S : Set A) :=
  Subgroup.le_normalizer_iff.2 fun u mem k fixes => mem_fixing.2
    ⟨G.mul_mem (G.mul_mem (le mem) fixes.1) (G.inv_mem (le mem)), fun p hp => by
      rw [mul_smul, mul_smul, (mem_fixing.1 fixes).2 _ (invariant _ (U.inv_mem mem) p hp), smul_inv_smul]⟩

theorem fixing_conj [DecidableEq Z] (g : A) : fixing (MulAut.conj g • G) (g • S) = MulAut.conj g • fixing G S := by
  rw [fixing, fixing, Subgroup.smul_inf, coe_smul_finset, SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj]
  rfl

/-- Each point that is fixed costs a factor of at most `#S` in the index. -/
theorem relIndex_fixing_le (invariant : Invariant G S) (subset : T ⊆ S) : (fixing G T).relIndex G ≤ #S ^ #T := by
  have meet : fixingSubgroup A (T : Set Z) = ⨅ p : T, MulAction.stabilizer A p.1 := by ext; simp [mem_fixingSubgroup_iff]
  grw [fixing, Subgroup.inf_relIndex_left, meet, Subgroup.relIndex_iInf_le, ← card_attach (s := T)]
  exact prod_le_pow_card _ _ _ fun p _ => relIndex_stabilizer_le 1 fun g mem => by simpa using invariant g mem _ (subset p.2)

end AnyHardCode.Advice
