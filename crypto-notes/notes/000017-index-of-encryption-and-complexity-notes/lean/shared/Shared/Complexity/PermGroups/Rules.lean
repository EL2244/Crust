import Shared.Complexity.PermGroups.SchreierSims

/-!
# Subgroups and cosets in polynomial time

The basic rules for `polytime`. Since codes are canonical, equality is a comparison of codes, and membership reduces to
it.
-/

noncomputable section

namespace Complexity

open Equiv PermGroups Pointwise

variable {α : Type} {e : α → Tree} {V ι : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (ι a)] {C D : ∀ a, Set (Perm (V a))} {G H : ∀ a, Subgroup (Perm (V a))} {T : ∀ a, Finset (Perm (V a))}
  {g : ∀ a, Perm (V a)}

/-! ## Reading a code -/

theorem PTime.points (h : PTime e C) : Listed e V := PTree.fst h

@[ptime] theorem PDec.isCoset (h : PTime e C) : PDec e fun a => IsCoset (C a) := (PTree.snd h).fst

@[ptime] protected theorem PTime.generators (h : PTime e C) : PTime e fun a => generators (C a) := (PTree.snd h).snd

@[ptime] theorem PTime.coeSubgroup (h : PTime e G) : PTime e fun a => (G a : Set (Perm (V a))) := h

theorem PTime.of_coeSubgroup (h : PTime e fun a => (G a : Set (Perm (V a)))) : PTime e G := h

@[ptime] theorem PDec.cosetNonempty (h : PTime e C) : PDec e fun a => (C a).Nonempty :=
  (PDec.nonempty h.generators).congr fun _ => generators_nonempty.symm

@[ptime] protected theorem PTime.pick (h : PTime e C) : PTime e fun a => pick (C a) :=
  h.generators.sorted.headD (.permOne h.points)

/-! ## Generating cosets and groups -/

@[ptime] theorem PTime.emptyCoset (hV : Listed e V) : PTime e fun a => (∅ : Set (Perm (V a))) :=
  have code : PTime e fun a => setCode (∅ : Set (Perm (V a))) :=
    ((PTime.allOf hV).pair ((PTime.const true).pair .empty)).congr fun a => by
      simp [setCode, isCoset_empty, ← Finset.not_nonempty_iff_eq_empty, generators_nonempty]
  code

/-- A coset is computed as soon as any generators are. -/
theorem PTime.hullFinset (hV : Listed e V) (hT : PTime e T) : PTime e fun a => hull (T a : Set (Perm (V a))) := by
  refine (PTime.optionElim (f := fun a b => spanned (b, (T a).image (b⁻¹ * ·))) hT.sorted.head? (.emptyCoset hV)
    (ptime_spanned (by polytime) (by polytime))).congr fun a => ?_
  cases h : Complexity.sorted (T a) with
  | nil => rw [← toFinset_sorted (T a), h]; simp
  | cons b l =>
    have hb : b ∈ (T a : Set (Perm (V a))) := mem_sorted.1 (by simp [h])
    rw [hull_eq_smul hb, groupOf_eq_closure hb, List.head?_cons, Option.elim_some, spanned, Finset.coe_image]
    rfl

@[ptime] theorem PTime.coePerms (hV : Listed e V) (hT : PTime e T) : PTime e fun a => (T a : Set (Perm (V a))) := by
  have test : PDec e fun a => IsCoset (T a : Set (Perm (V a))) :=
    show PDec e fun a => ∀ x ∈ T a, ∀ y ∈ T a, ∀ z ∈ T a, x * y⁻¹ * z ∈ T a by polytime
  have full : PTime (Complexity.sub e fun a => ¬IsCoset (T a : Set (Perm (V a)))) fun p =>
      setCode (T p.1 : Set (Perm (V p.1))) :=
    ((PTime.allOf hV).pair ((PTime.const false).pair hT)).restrict.congr fun p => by
      simp [setCode, p.2, Finset.coe_injective (coe_generators_of_not_isCoset p.2)]
  exact test.branch (PTime.congr (PTime.hullFinset hV hT).restrict fun p => p.2.hull_eq.symm) full

@[ptime] protected theorem PTime.hull (h : PTime e C) : PTime e fun a => hull (C a) :=
  (PTime.hullFinset h.points h.generators).congr fun _ => (hull_generators _).symm

@[ptime] theorem PTime.singletonCoset (hg : PTime e g) : PTime e fun a => ({g a} : Set (Perm (V a))) :=
  (PTime.coePerms hg.equivCoe.listed hg.singleton).congr fun _ => (Finset.coe_singleton _).symm

@[ptime] theorem PTime.permsOfList {l : ∀ a, List (Perm (V a))} (hV : Listed e V) (hl : PTime e l) :
    PTime e fun a => {g | g ∈ l a} := (PTime.coePerms hV hl.toFinset).congr fun _ => by ext; simp

@[ptime] theorem PTime.subgroupClosure (h : PTime e C) : PTime e fun a => Subgroup.closure (C a) :=
  .of_coeSubgroup ((PTime.hullFinset h.points ((PTime.permOne h.points).insert h.generators)).congr fun _ => by
    rw [Finset.coe_insert, hull_insert_one, closure_generators])

/-- The coset that a family of cosets generates. If their union is a coset, as in a descent, this is the union. -/
theorem PTime.hullUnion {s : ∀ a, Finset (ι a)} {F : ∀ a, ι a → Set (Perm (V a))} (hV : Listed e V) (hs : PTime e s)
    (hF : PTime (Complexity.sub (ext e ι) fun p => p.2 ∈ s p.1) fun p => F p.1.1 p.1.2) :
    PTime e fun a => hull {g | ∃ i ∈ s a, g ∈ F a i} := by
  have all := hs.sorted.flatMap_of_mem (f := fun a i => Complexity.sorted (generators (F a i)))
    (hF.generators.sorted.pull (fun p : {p : Σ a, ι a // p.2 ∈ Complexity.sorted (s p.1)} =>
      ⟨p.1, mem_sorted.1 p.2⟩) .self)
  refine (PTime.permsOfList hV all).hull.congr fun a => hull_eq_hull (fun g ⟨i, hi, hg⟩ => ?_) fun g hg => ?_
  · exact hull_mono (fun h hh => List.mem_flatMap.2 ⟨i, mem_sorted.2 hi, mem_sorted.2 hh⟩) (subset_hull_generators hg)
  · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.1 hg
    exact subset_hull ⟨i, mem_sorted.1 hi, mem_of_mem_generators (mem_sorted.1 hg)⟩

/-- A coset that is the union of polynomially many computed sets is computed. -/
theorem PTime.of_union {s : ∀ a, Finset (ι a)} (F : ∀ a, ι a → Set (Perm (V a))) (hV : Listed e V) (hs : PTime e s)
    (hF : PTime (Complexity.sub (ext e ι) fun p => p.2 ∈ s p.1) fun p => F p.1.1 p.1.2) (coset : ∀ a, IsCoset (C a))
    (union : ∀ a g, g ∈ C a ↔ ∃ i ∈ s a, g ∈ F a i) : PTime e C :=
  (PTime.hullUnion hV hs hF).congr fun a => (coset a).hull_eq.symm.trans (congrArg hull (Set.ext (union a)))

theorem PTime.smulCoset (hg : PTime e g) (h : PTime e C) : PTime e fun a => g a • C a := by
  have hV := h.points
  have shifted : PTime e fun a => g a • (generators (C a) : Set (Perm (V a))) :=
    (PTime.coePerms (T := fun a => (generators (C a)).image (g a * ·)) hV (by polytime)).congr
      fun _ => Finset.coe_image.symm
  refine (PDec.isCoset h).branch (PTime.congr shifted.hull.restrict fun p => ?_)
    (PTime.congr shifted.restrict fun p => ?_)
  · rw [← smul_hull, hull_generators, p.2.hull_eq]
  · rw [coe_generators_of_not_isCoset p.2]

@[ptime] theorem _root_.PermGroups.PAct.cosets : PAct e V fun a => Set (Perm (V a)) :=
  PTime.smulCoset PTime.var.fst PTime.var.snd

@[ptime] protected theorem PTime.groupOf (h : PTime e C) : PTime e fun a => groupOf (C a) :=
  (h.pick.permInv.smulCoset h).subgroupClosure.congr fun a => by
    obtain eq | ne := (C a).eq_empty_or_nonempty
    · simp [eq, groupOf, ← Set.image_smul]
    · exact groupOf_eq_closure (pick_mem ne)

@[ptime] theorem PTime.subgroupBot (hV : Listed e V) : PTime e fun a => (⊥ : Subgroup (Perm (V a))) :=
  (PTime.emptyCoset hV).subgroupClosure.congr fun _ => Subgroup.closure_empty.symm

@[ptime] theorem PTime.subgroupTop (hV : Listed e V) : PTime e fun a => (⊤ : Subgroup (Perm (V a))) :=
  (PTime.coePerms (T := fun a => Finset.univ.image fun p : V a × V a => swap p.1 p.2) hV
    (by polytime)).subgroupClosure.congr fun _ => (Perm.eq_top_of_forall_swap_mem fun v w =>
      Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(v, w), Finset.mem_univ _, rfl⟩))).symm

@[ptime] theorem PTime.univCoset (hV : Listed e V) : PTime e fun a => (Set.univ : Set (Perm (V a))) :=
  (PTime.subgroupTop hV).coeSubgroup

@[ptime] theorem PTime.subgroupSup (hG : PTime e G) (hH : PTime e H) : PTime e fun a => G a ⊔ H a :=
  (PTime.coePerms hG.coeSubgroup.points
    (hG.coeSubgroup.generators.union hH.coeSubgroup.generators)).subgroupClosure.congr fun _ => by
      simp only [Finset.coe_union, Subgroup.closure_union, closure_generators, Subgroup.closure_eq]

/-! ## Tests -/

@[ptime] theorem PDec.memCoset (hg : PTime e g) (h : PTime e C) : PDec e fun a => g a ∈ C a := by
  classical
  refine ((PDec.isCoset h).ite (.eq (.hullFinset h.points (hg.insert h.generators)) h) (.mem hg h.generators)).congr
    fun a => ?_
  split
  case isFalse no => rw [← Finset.mem_coe, coe_generators_of_not_isCoset no]
  case isTrue coset =>
    rw [Finset.coe_insert]
    refine ⟨fun mem => Set.Subset.antisymm (coset.hull_subset ?_) fun _ hσ => ?_,
      fun eq => (Set.ext_iff.1 eq _).1 (subset_hull (Set.mem_insert ..))⟩
    · exact Set.insert_subset mem fun _ => mem_of_mem_generators
    · exact hull_mono (Set.subset_insert ..) (subset_hull_generators hσ)

@[ptime] theorem PDec.memSubgroup (hg : PTime e g) (h : PTime e G) : PDec e fun a => g a ∈ G a :=
  PDec.memCoset hg h.coeSubgroup

@[ptime] theorem PDec.subgroupLe (hH : PTime e H) (hG : PTime e G) : PDec e fun a => H a ≤ G a :=
  (PDec.eq (hH.subgroupSup hG) hG).congr fun _ => sup_eq_right.symm

/-! ## Sizes of codes -/

@[ptime] theorem Bounded.subgroups (hV : Listed e V) : Bounded e fun a => Subgroup (Perm (V a)) := by
  have few : Bounded e fun a => {T : Finset (Perm (V a)) // T.card ≤ Fintype.card (V a) * Fintype.card (V a)} :=
    (SmallIf.finset_card_le (by polytime) (.permutations hV)).bounded_subtype
  refine few.of_surjective (f := fun a T => Subgroup.closure (T.1 : Set (Perm (V a)))) (by polytime) fun a G => ?_
  obtain ⟨T, -, eq, le⟩ := Subgroup.exists_finset_closure_eq (G : Set (Perm (V a)))
  refine ⟨⟨T, (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (le.trans ?_)⟩, eq.trans (Subgroup.closure_eq _)⟩
  calc _ ≤ Nat.card (Perm (V a)) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ ≤ Fintype.card (V a) ^ Fintype.card (V a) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; exact Nat.factorial_le_pow _
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem Bounded.cosets (hV : Listed e V) : Bounded e fun a => {C : Set (Perm (V a)) // IsCoset C} := by
  refine Bounded.of_surjective (β := fun a => Option (Perm (V a) × Subgroup (Perm (V a))))
    (f := fun a o => ⟨hull (o.elim ∅ fun s => s.1 • (s.2 : Set (Perm (V a)))), isCoset_hull⟩) (by polytime)
    (by polytime) fun a ⟨C, coset⟩ => ?_
  obtain rfl | ⟨b, hb⟩ := C.eq_empty_or_nonempty
  exacts [⟨none, Subtype.ext hull_empty⟩,
    ⟨some (b, groupOf C), Subtype.ext ((congrArg hull (coset.eq_smul hb).symm).trans coset.hull_eq)⟩]

theorem SmallIf.isCoset (hV : Listed e V) : SmallIf e fun a (C : Set (Perm (V a))) => IsCoset C :=
  (Bounded.cosets hV).imp fun _ h => ⟨h.1, fun a C hC => h.2 a ⟨C, hC⟩⟩

end Complexity
