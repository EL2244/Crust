import Shared.Complexity.PermGroups.Rules

/-! Subgroups of polynomial index, and cosets of polynomial size. Numbers are compared with bounds given in unary. -/

noncomputable section

namespace Complexity

open Equiv PermGroups Pointwise

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {C D : ∀ a, Set (Perm (V a))} {G H : ∀ a, Subgroup (Perm (V a))} {n : α → ℕ} {P : ∀ a, Perm (V a) → Prop}

theorem PTime.exists_transversal (hG : PTime e G) (test : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ H p.1)
    (index : PBound e fun a => (H a).relIndex (G a)) :
    ∃ R : ∀ a, Finset (Perm (V a)), PTime e R ∧ ∀ a, IsTransversal (G a) (H a) (R a) := by
  have := exists_schreier_generators hG.coeSubgroup.points hG.coeSubgroup.generators test
  simp only [closure_generators, Subgroup.closure_eq] at this
  obtain ⟨R, _, hR, _, spec⟩ := this index
  exact ⟨R, hR, fun a => (spec a).1⟩

/-- A subgroup of polynomial index with a membership test can be computed. -/
theorem PTime.inf_of_relIndex (hG : PTime e G) (test : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ H p.1)
    (index : PBound e fun a => (H a).relIndex (G a)) : PTime e fun a => G a ⊓ H a := by
  have := exists_schreier_generators hG.coeSubgroup.points hG.coeSubgroup.generators test
  simp only [closure_generators, Subgroup.closure_eq] at this
  obtain ⟨_, T, _, hT, spec⟩ := this index
  exact (PTime.coePerms hG.coeSubgroup.points hT).subgroupClosure.congr fun a => (spec a).2.symm

theorem PDec.relIndex_le (hG : PTime e G) (test : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ H p.1)
    (hn : PTime e n) : PDec e fun a => (H a).relIndex (G a) ≤ n a := by
  obtain ⟨R, hR, spec⟩ := exists_representatives hG.coeSubgroup.points hG.coeSubgroup.generators hn test
  simp only [closure_generators, Subgroup.closure_eq] at spec
  exact (PDec.leNat hR.card hn).congr fun a =>
    ⟨(spec a).2.1.card_le.trans, fun few => ((spec a).2.2 few).card_eq.ge.trans few⟩

theorem PDec.order_le (hG : PTime e G) (hn : PTime e n) : PDec e fun a => Nat.card (G a) ≤ n a :=
  have hV := hG.coeSubgroup.points
  (PDec.relIndex_le (H := fun _ => ⊥) hG (by polytime) hn).congr fun a => by rw [Subgroup.relIndex_bot_left]

/-- The elements of a coset that pass a test, if these form a coset of a subgroup `H` of polynomial index. -/
theorem PTime.subcoset (H : ∀ a, Subgroup (Perm (V a))) (hC : PTime e C) (coset : ∀ a, IsCoset (C a))
    (hP : PDec (ext e fun a => Perm (V a)) fun p => P p.1 p.2)
    (test : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ H p.1)
    (index : PBound e fun a => (H a).relIndex (groupOf (C a)))
    (passes : ∀ a, ∀ g ∈ C a, ∀ h ∈ C a, P a g → (P a h ↔ g⁻¹ * h ∈ H a)) :
    PTime e fun a => {g | g ∈ C a ∧ P a g} := by
  classical
  obtain ⟨R, hR, reps⟩ := hC.groupOf.exists_transversal test index
  obtain ⟨K, hK, eq⟩ : ∃ K : ∀ a, Subgroup (Perm (V a)), PTime e K ∧ ∀ a, K a = groupOf (C a) ⊓ H a :=
    ⟨_, hC.groupOf.inf_of_relIndex test index, fun _ => rfl⟩
  refine PTime.of_union (s := fun a => ((R a).image (pick (C a) * ·)).filter fun g => g ∈ C a ∧ P a g)
    (fun a g => g • (K a : Set (Perm (V a)))) hC.points (by polytime) (by polytime)
    (fun a x hx y hy z hz => ?_) fun a g => ?_
  · have mem := coset a hx.1 hy.1 hz.1
    exact ⟨mem, (passes a x hx.1 _ mem hx.2).2 (by simpa [mul_assoc] using (passes a y hy.1 z hz.1 hy.2).1 hz.2)⟩
  simp only [Finset.mem_filter, mem_smul_iff, SetLike.mem_coe, eq, Subgroup.mem_inf]
  constructor
  · rintro ⟨hg, pass⟩
    have base := pick_mem ⟨g, hg⟩
    obtain ⟨r, hr, same⟩ := (reps a).covers _ (inv_mul_mem_groupOf base hg)
    have mem := (coset a).mul_mem base ((reps a).mem r hr)
    refine ⟨_, ⟨Finset.mem_image_of_mem _ hr, mem, (passes a g hg _ mem pass).2 ?_⟩, inv_mul_mem_groupOf mem hg, ?_⟩
    · simpa [mul_assoc] using (H a).inv_mem same
    · simpa [mul_assoc] using same
  · rintro ⟨c, ⟨-, hc, pass⟩, hG, hH⟩
    have hg := ((coset a).mem_iff hc).2 hG
    exact ⟨hg, (passes a c hc g hg pass).2 hH⟩

/-- The elements of a coset of polynomial size can be listed. -/
theorem PTime.exists_elements (hC : PTime e C) (coset : ∀ a, IsCoset (C a)) (few : PBound e fun a => (C a).ncard) :
    ∃ T : ∀ a, Finset (Perm (V a)), PTime e T ∧ ∀ a g, g ∈ T a ↔ g ∈ C a := by
  classical
  have hV := hC.points
  obtain ⟨R, hR, reps⟩ := hC.groupOf.exists_transversal (H := fun _ => ⊥) (by polytime)
    ((few.add (.const 1)).of_le fun a => by
      obtain eq | ⟨b, hb⟩ := (C a).eq_empty_or_nonempty
      · exact (Subgroup.relIndex_eq_one.2 (groupOf_le (by simp [eq]))).trans_le (Nat.le_add_left ..)
      · rw [(coset a).ncard_eq hb, Subgroup.relIndex_bot_left]
        omega)
  refine ⟨fun a => ((R a).image (pick (C a) * ·)).filter (· ∈ C a), by polytime, fun a g => ?_⟩
  refine Finset.mem_filter.trans (and_iff_right_of_imp fun hg => ?_)
  obtain ⟨r, hr, same⟩ := (reps a).covers _ (inv_mul_mem_groupOf (pick_mem ⟨g, hg⟩) hg)
  exact Finset.mem_image.2 ⟨r, hr, by rw [inv_mul_eq_one.1 (Subgroup.mem_bot.1 same), mul_inv_cancel_left]⟩

theorem PTime.inter_of_ncard (hC : PTime e C) (hD : PTime e D) (coset : ∀ a, IsCoset (C a))
    (few : PBound e fun a => (C a).ncard) : PTime e fun a => C a ∩ D a := by
  classical
  obtain ⟨T, hT, spec⟩ := hC.exists_elements coset few
  exact (PTime.coePerms (T := fun a => (T a).filter (· ∈ D a)) hC.points (by polytime)).congr fun a => by
    ext g
    simp [spec]

/-- To compute the elements of a set that pass a test, one may assume that the set is a coset. -/
theorem PTime.sep_of_coset (hC : PTime e C) (hP : PDec (ext e fun a => Perm (V a)) fun p => P p.1 p.2)
    (h : PTime (Complexity.sub e fun a => IsCoset (C a)) fun p => {g | g ∈ C p.1 ∧ P p.1 g}) :
    PTime e fun a => {g | g ∈ C a ∧ P a g} := by
  classical
  refine (PDec.isCoset hC).branch h
    (PTime.congr (PTime.coePerms hC.points (hC.generators.finsetFilter hP)).restrict fun p => Set.ext fun g => ?_)
  rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, coe_generators_of_not_isCoset p.2]
  rfl

end Complexity
