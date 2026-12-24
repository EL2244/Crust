import Shared.Algebra.Groups.Index

/-! # Commutators and orders of subgroups -/

namespace AnyHardCode.Advice
open Subgroup (normalizer)
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {H N R U U' : Subgroup G}

/-- Commutators may be computed modulo a subgroup that both groups normalize. -/
theorem commutator_sup_le (normal : U ≤ normalizer R) (normal' : U' ≤ normalizer R) : ⁅R ⊔ U, R ⊔ U'⁆ ≤ R ⊔ ⁅U, U'⁆ := by
  simp only [Subgroup.commutator_le, ← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left, normal, normal']
  rintro _ ⟨r, hr, u, hu, rfl⟩ _ ⟨r', hr', u', hu', rfl⟩
  have conj := Subgroup.le_normalizer_iff.1 (le_refl (Subgroup.normalizer (R : Set G)))
  have moved : r * (u * r' * u⁻¹) * (u * u' * u⁻¹ * r⁻¹ * (u * u' * u⁻¹)⁻¹) ∈ R :=
    mul_mem (mul_mem hr (conj u (normal hu) r' hr'))
      (conj _ (mul_mem (mul_mem (normal hu) (normal' hu')) (inv_mem (normal hu))) _ (inv_mem hr))
  simpa [commutatorElement_def, mul_assoc] using
    mul_mem (Subgroup.mul_mem_sup moved (Subgroup.commutator_mem_commutator hu hu')) (Subgroup.mem_sup_left (inv_mem hr'))

theorem isSolvable_of_le (le : N ≤ H) [Group.IsSolvable H] : Group.IsSolvable N :=
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)

theorem isSolvable_of_commutator (solvable : Group.IsSolvable (⁅N, N⁆ : Subgroup G)) : Group.IsSolvable N :=
  Group.isSolvable_of_ker_le_range (Subgroup.inclusion N.commutator_le_self) Abelianization.of fun n mem =>
    ⟨⟨n, N.map_subtype_commutator ▸ Subgroup.mem_map_of_mem _ (Abelianization.ker_of N ▸ mem)⟩, rfl⟩

theorem le_normalizer_commutator (normal : H ≤ normalizer N) : H ≤ normalizer ((⁅N, N⁆ : Subgroup G) : Set G) := by
  refine Subgroup.le_normalizer_closure_iff.2 ?_
  rintro h hh _ ⟨m, hm, n, hn, rfl⟩
  exact conjugate_commutatorElement m n h ▸ Subgroup.commutator_mem_commutator ((normal hh m).1 hm) ((normal hh n).1 hn)

@[gcongr] theorem relIndex_mono [Finite G] (above : U ≤ U') (le : N ≤ H) : U'.relIndex N ≤ U.relIndex H :=
  (Subgroup.relIndex_le_of_le_left above Subgroup.index_ne_zero_of_finite).trans
    (Subgroup.relIndex_le_of_le_right le Subgroup.index_ne_zero_of_finite)

/-- A proper subgroup has at most half the order. -/
theorem log_card_lt [Finite G] (proper : N < H) : Nat.log 2 (Nat.card N) < Nat.log 2 (Nat.card H) := by
  grw [← Subgroup.two_mul_card_le_of_lt proper, mul_comm, Nat.log_mul_base one_lt_two Nat.card_pos.ne']
  exact Nat.lt_succ_self _

theorem log_card_le {V : Type} [Fintype V] (H : Subgroup (Equiv.Perm V)) : Nat.log 2 (Nat.card H) ≤ Fintype.card V ^ 2 := by
  have : Nat.card H ≤ 2 ^ Fintype.card V ^ 2 := calc
    _ ≤ (Fintype.card V).factorial := H.card_le_card_group.trans_eq (by rw [Nat.card_perm, Nat.card_eq_fintype_card])
    _ ≤ (2 ^ Fintype.card V) ^ Fintype.card V := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = _ := by ring
  grw [this, Nat.log_pow one_lt_two]

end AnyHardCode.Advice
