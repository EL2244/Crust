import GroupDiameter.Diameter

/-! # The case of a subgroup (Section 1.3)

The uniform measure on a subgroup is unchanged by doubling, and its `a_t` counts orbits. For it, Theorem 1.4 becomes
the bound of Bochert and Jordan on multiple transitivity. -/

open Equiv Finset MulAction

namespace GroupDiameter

section
variable {G : Type} [Group G] [Finite G] (H : Subgroup G)

theorem mem_support_unifSubgroup {g : G} : g ∈ (unifSubgroup H).support ↔ g ∈ H := by simp [unifSubgroup]

/-- Doubling does not change the uniform measure on a subgroup. -/
theorem unifSubgroup_mul_self : unifSubgroup H * unifSubgroup H = unifSubgroup H := Law.ext' fun f =>
  ((unif H).ex_congr fun g => ex_unif_comp (law_mul_left g) fun h : H => f h).trans (Law.ex_const _ _)

theorem unifSubgroup_pow {r : ℕ} (hr : 1 ≤ r) : unifSubgroup H ^ r = unifSubgroup H :=
  IsIdempotentElem.pow_eq (unifSubgroup_mul_self H) (by omega)

theorem symmetrize_unifSubgroup : symmetrize (unifSubgroup H) = unifSubgroup H := by
  have : (unifSubgroup H).map (·⁻¹) = unifSubgroup H := Law.ext' fun f => ex_unif_comp law_inv fun h : H => f h
  rw [symmetrize, this, unifSubgroup_mul_self]

end

variable {n t r : ℕ} {G : Subgroup (Perm (Fin n))}

/-- This is Burnside's lemma. -/
theorem collisions_count_orbits : CollisionsCountOrbits := by
  intro n t G
  have := Fintype.ofFinite G
  have fixed (g : G) : #{x : Tuple n t | g.1 • x = x} = (fixedBy (Tuple n t) g).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp; rfl
  rw [collisions_eq_fixedTuples, symmetrize_unifSubgroup, fixedTuples, unifSubgroup, Law.ex_map, ex_unif,
    div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)]
  simp only [fixed]
  exact_mod_cast sum_ncard_fixedBy G (Tuple n t)

theorem collisions_le_one_of_transitive (h : IsMultiplyPretransitive G (Fin n) t) :
    collisions t (unifSubgroup G) ≤ 1 := by
  rw [collisions_count_orbits, Nat.cast_le_one, Finite.card_le_one_iff_subsingleton]
  exact (pretransitive_iff_subsingleton_quotient _ _).1 h

/-- A `t`-transitive group mixes `t` points. -/
theorem mixes_of_transitive (ht : t ≤ n) (h : IsMultiplyPretransitive G (Fin n) t) : Mixes (unifSubgroup G) t :=
  ⟨ht, (collisions_le_one_of_transitive h).trans one_le_two⟩

/-- A walk on a subgroup can become uniform up to sign, with error below 1, only if the subgroup contains the
alternating group. -/
theorem UniformUpToSign.alternatingGroup_le {ε : ℝ} (h : UniformUpToSign ε (unifSubgroup G ^ r)) (hε : ε < 1) :
    alternatingGroup (Fin n) ≤ G := fun g even => by
  have inside (g) (hg : g ∈ (unifSubgroup G ^ r).support) : g ∈ Subgroup.closure (G : Set (Perm (Fin n))) :=
    (IsProductOfAtMost.of_walk (fun _ hs => .inr ((mem_support_unifSubgroup G).1 hs)) hg).mem_closure
  obtain ⟨s, hs, reached⟩ := h.near_support hε inside (.inl even)
  simpa using mul_mem (IsProductOfAtMost.of_step hs).mem_closure (inside _ reached)

/-- **The bound of Bochert and Jordan.** -/
theorem jordan_bound : JordanBound :=
  (WholeGroupFrom.uniform_pow whole_group).mono fun _ ⟨_, _, uniform⟩ t _ past transitive =>
    (uniform t _ past past.one_le_log_t (mixes_of_transitive past.le transitive)).alternatingGroup_le (by norm_num)

end GroupDiameter
