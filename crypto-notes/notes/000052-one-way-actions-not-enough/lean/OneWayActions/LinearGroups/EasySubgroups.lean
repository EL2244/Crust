import OneWayActions.LinearGroups.Thin
import OneWayActions.LinearGroups.Copies

/-!
# The three kinds of subgroup are thin

A solvable group never contains all six elementary matrices of a copy of `SL₃`. A monomial transvection moves along a vector
with two nonzero coordinates. And a transvection that preserves a subspace either moves along that subspace, or fixes it
pointwise.
-/

noncomputable section
namespace OneWayActions.LinearGroups.Copy
open Matrix
open Fintype (card)

variable {E F : Type} [Field E] [Field F] [Algebra F E] {m n : ℕ} (C : Copy E F m n) {H : Subgroup (GL (Fin n) F)}

/-- How an embedded transvection moves a vector. -/
theorem embed_mulVec_sub {h : GL (Fin m) E} {c d : Fin m → E} (eq : h.val = 1 + vecMulVec c d) (v : Fin n → F) :
    (C.embed h).val *ᵥ v - v = C.incl ((d ⬝ᵥ C.proj v) • c) := by
  rw [embed_mulVec, eq, add_mulVec, one_mulVec, add_sub_cancel_left, add_sub_cancel_left, vecMulVec_mulVec, op_smul_eq_smul]

theorem isThin_of_isSolvable (solvable : Group.IsSolvable H) : IsThin (H.comap C.embed) 0 :=
  ⟨∅, by simp, fun _ _ elementary => elementary.not_isSolvable.elim <|
    Group.isSolvable_of_isSolvable_injective (f := C.embed.subgroupComap H) fun _ _ eq =>
      Subtype.ext (C.embed_injective (congrArg Subtype.val eq))⟩

variable [Fintype F]

theorem isThin_of_isMonomial (monomial : IsMonomial H) : IsThin (H.comap C.embed) (n ^ 2 * card F) := by
  obtain ⟨b, permutes⟩ := monomial
  let difference (p : (Fin n × Fin n) × F) : Fin m → E := C.proj (p.2 • b p.1.2 - b p.1.1)
  refine ⟨Set.range difference, ?_, fun c d elementary => ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact (Finite.card_range_le difference).trans (by simp [sq])
  obtain ⟨h, mem, eq⟩ := elementary.mem 0 1 (by decide)
  obtain ⟨i, moved⟩ : ∃ i, d 1 ⬝ᵥ C.proj (b i) ≠ 0 := by
    by_contra! fixed
    apply elementary.dot_self_ne_zero 1
    rw [← C.proj_incl (c 1), ← b.sum_repr (C.incl (c 1))]
    simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, fixed, smul_zero, Finset.sum_const_zero]
  obtain ⟨j, s, image⟩ := permutes _ mem i
  exact ⟨0, _, moved, .inl ⟨((i, j), s), by simp only [difference, ← image, C.embed_mulVec_sub eq, C.proj_incl]⟩⟩

variable [Fintype E]

/-- Few functionals over `E` vanish on a large subspace over `F`. -/
theorem card_perp_le (V : Submodule F (Fin n → F)) :
    Nat.card (Submodule.span E (C.proj '' V)).perp * Nat.card V ≤ card F ^ n := by
  set X := Submodule.span E (C.proj '' V)
  have whole : Nat.card (Fin m → E) = Nat.card X * Nat.card X.perp := by
    rw [Module.natCard_eq_pow_finrank (K := E) (V := X), Module.natCard_eq_pow_finrank (K := E) (V := X.perp), ← pow_add,
      X.finrank_add_finrank_perp]
    simp
  have injection : Nat.card (V × (Fin m → E)) ≤ Nat.card (X × (Fin n → F)) := by
    refine Nat.card_le_card_of_injective
      (fun p => (⟨C.proj p.1, Submodule.subset_span ⟨_, p.1.2, rfl⟩⟩, p.1 + C.incl p.2)) ?_
    rintro ⟨v, u⟩ ⟨v', u'⟩ eq
    obtain ⟨projections, sums⟩ : C.proj v = C.proj v' ∧ v + C.incl u = v' + C.incl u' := by simpa using eq
    obtain rfl : u = u' := by simpa [projections, C.proj_incl] using congrArg C.proj sums
    simpa using sums
  rw [Nat.card_prod, Nat.card_prod, whole, mul_comm, mul_assoc] at injection
  simpa using Nat.le_of_mul_le_mul_left injection Nat.card_pos

theorem isThin_of_keepsMiddleSubspace (keeps : KeepsMiddleSubspace H) :
    IsThin (H.comap C.embed) (2 * card F ^ (3 * n / 4)) := by
  obtain ⟨V, lower, upper, invariant⟩ := keeps
  have size : Nat.card V = card F ^ Module.finrank F V := by simpa using Module.natCard_eq_pow_finrank (K := F) (V := V)
  have vectors : (C.incl ⁻¹' V).ncard ≤ card F ^ (3 * n / 4) :=
    calc _ ≤ (V : Set (Fin n → F)).ncard :=
          Set.ncard_le_ncard_of_injOn C.incl (fun _ => id) (Function.LeftInverse.injective C.proj_incl).injOn
      _ = card F ^ Module.finrank F V := (Nat.card_coe_set_eq _).symm.trans size
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have functionals : ((Submodule.span E (C.proj '' V)).perp : Set (Fin m → E)).ncard ≤ card F ^ (3 * n / 4) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.le_of_mul_le_mul_right ((C.card_perp_le V).trans ?_) Nat.card_pos
    rw [size, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  refine ⟨C.incl ⁻¹' V ∪ (Submodule.span E (C.proj '' V)).perp, (Set.ncard_union_le _ _).trans (by omega),
    fun c d elementary => ?_⟩
  obtain ⟨h, mem, eq⟩ := elementary.mem 0 1 (by decide)
  by_cases! fixes : ∀ v ∈ V, d 1 ⬝ᵥ C.proj v = 0
  · refine ⟨1, 1, one_ne_zero, .inr (.inr (Submodule.mem_perp_span.2 ?_))⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [one_smul, dotProduct_comm, fixes v hv]
  · obtain ⟨v, hv, moved⟩ := fixes
    have along := V.sub_mem (invariant _ mem v hv) hv
    rw [C.embed_mulVec_sub eq] at along
    exact ⟨0, _, moved, .inl (.inl along)⟩

/-- **Every easy subgroup is thin.** -/
theorem isThin_of_isEasy (easy : IsEasy H) (large : n ^ 2 * card F ≤ 2 * card F ^ (3 * n / 4)) :
    IsThin (H.comap C.embed) (2 * card F ^ (3 * n / 4)) := by
  rcases easy with solvable | monomial | keeps
  · exact (C.isThin_of_isSolvable solvable).mono le_rfl (Nat.zero_le _)
  · exact (C.isThin_of_isMonomial monomial).mono le_rfl large
  · exact C.isThin_of_keepsMiddleSubspace keeps

end OneWayActions.LinearGroups.Copy
