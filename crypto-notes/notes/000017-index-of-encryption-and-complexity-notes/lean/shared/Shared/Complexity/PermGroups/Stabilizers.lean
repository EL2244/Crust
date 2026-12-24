import Shared.Complexity.PermGroups.SmallIndex

/-!
# Orbits, transporters and pointwise stabilizers

Each rule comes twice: for objects of a type that can be listed, where `polytime` applies it by itself, and for objects
such as sets of points, where the number of possible images has to be bounded.
-/

noncomputable section

open Complexity Equiv MulAction PermGroups Pointwise

theorem PermGroups.card_orb_eq_relIndex {A X : Type} [Group A] [MulAction A X] [Fintype X] (G : Subgroup A) (p : X) :
    (orb G p).card = (stabilizer A p).relIndex G := by
  rw [← Set.ncard_coe_finset, coe_orb, ← index_stabilizer]
  rfl

theorem PermGroups.coe_fixing {A X : Type} [Group A] [MulAction A X] (G : Subgroup A) (S : Finset X) :
    (fixing G S : Set A) = transporter G S fun p => p := Set.ext fun _ => mem_fixing

namespace Complexity

variable {α : Type} {e : α → Tree} {V X : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (X a)] [∀ a, MulAction (Perm (V a)) (X a)] {C : ∀ a, Set (Perm (V a))} {G : ∀ a, Subgroup (Perm (V a))}
  {p q : ∀ a, X a} {S Γ : ∀ a, Finset (X a)} {f : ∀ a, X a → X a}

theorem PTime.sending_of_bound (act : PAct e V X) (hC : PTime e C) (hp : PTime e p) (hq : PTime e q)
    (coset : ∀ a, IsCoset (C a)) (few : PBound e fun a => (Γ a).card) (images : ∀ a, ∀ g ∈ C a, g • p a ∈ Γ a) :
    PTime e fun a => sending (C a) (p a) (q a) := by
  refine hC.subcoset (P := fun a g => g • p a = q a) (fun a => stabilizer _ (p a)) coset (by polytime)
    (show PDec (ext e fun a => Perm (V a)) fun x => x.2 • p x.1 = p x.1 by polytime)
    ((few.add (.const 1)).of_le fun a => ?_) fun a g _ h _ sends => by rw [inv_mul_mem_stabilizer, sends]
  obtain eq | ⟨b, hb⟩ := (C a).eq_empty_or_nonempty
  · exact (Subgroup.relIndex_eq_one.2 (groupOf_le (by simp [eq]))).trans_le (Nat.le_add_left ..)
  · exact Nat.le_succ_of_le (relIndex_stabilizer_le b fun g hg => images a _ ((coset a).mul_mem hb hg))

theorem PTime.transporter_of_bound (act : PAct e V X) (hC : PTime e C) (hS : PTime e S)
    (hf : PTime (ext e X) fun x => f x.1 x.2) (coset : ∀ a, IsCoset (C a)) (few : PBound e fun a => (Γ a).card)
    (images : ∀ a, ∀ g ∈ C a, ∀ p ∈ S a, g • p ∈ Γ a) : PTime e fun a => transporter (C a) (S a) (f a) := by
  let State (a) := {D : Set (Perm (V a)) // IsCoset D ∧ D ⊆ C a}
  let next (a) (D : State a) (p : {p // p ∈ Complexity.sorted (S a)}) : State a :=
    ⟨sending D.1 p.1 (f a p.1), D.2.1.sending _ _, fun _ h => D.2.2 h.1⟩
  have step : PTime (ext (ext e State) fun x => {p // p ∈ Complexity.sorted (S x.1)}) fun x =>
      sending x.1.2.1 x.2.1 (f x.1.1 x.2.1) :=
    .sending_of_bound (Γ := fun x => Γ x.1.1) (by polytime) (by polytime) (by polytime) (by polytime)
      (fun x => x.1.2.2.1) (by polytime) fun x g hg => images _ g (x.1.2.2.2 hg) _ (mem_sorted.1 x.2.2)
  have mem (a g) (l : List {p // p ∈ Complexity.sorted (S a)}) (D : State a) :
      g ∈ (l.foldl (next a) D).1 ↔ g ∈ D.1 ∧ ∀ p ∈ l, g • p.1 = f a p.1 := by
    induction l generalizing D with
    | nil => simp
    | cons p l ih => rw [List.foldl_cons, ih, List.forall_mem_cons, ← and_assoc]; rfl
  refine (PTime.foldl (f := next) (x := fun a => ⟨C a, coset a, fun _ h => h⟩)
    ((SmallIf.isCoset hC.points).mono fun _ _ => And.left).bounded_subtype hS.sorted.attach hC step).subtypeVal.congr
    fun a => Set.ext fun g => ?_
  rw [mem]
  exact and_congr_right fun _ =>
    ⟨fun h p _ => h _ (mem_sorted.1 p.2), fun h p hp => h ⟨p, mem_sorted.2 hp⟩ (List.mem_attach ..)⟩

/-- The pointwise stabilizer of a part of an invariant set. -/
theorem PTime.fixing_of_subset (act : PAct e V X) (hG : PTime e G) (hS : PTime e S) (hΓ : PTime e Γ)
    (invariant : ∀ a, Invariant (G a) (Γ a)) (subset : ∀ a, S a ⊆ Γ a) : PTime e fun a => fixing (G a) (S a) :=
  .of_coeSubgroup ((PTime.transporter_of_bound (f := fun _ p => p) act hG.coeSubgroup hS .var (fun _ => isCoset_coe _)
    hΓ.card.pbound fun a g hg p hp => invariant a g hg p (subset a hp)).congr fun _ => coe_fixing ..)

/-- The kernel of the action on an invariant set. -/
theorem PTime.fixing_of_invariant (act : PAct e V X) (hG : PTime e G) (hS : PTime e S)
    (invariant : ∀ a, Invariant (G a) (S a)) : PTime e fun a => fixing (G a) (S a) :=
  .fixing_of_subset act hG hS hS invariant fun _ _ h => h

@[ptime] theorem PDec.invariant (act : PAct e V X) (hG : PTime e G) (hS : PTime e S) :
    PDec e fun a => Invariant (G a) (S a) := by
  classical
  refine PDec.congr (p := fun a => ∀ g ∈ generators (G a : Set (Perm (V a))), ∀ p ∈ S a, g • p ∈ S a) (by polytime)
    fun a => ⟨fun h g hg => h g (mem_of_mem_generators hg), fun h g hg => mem_stabilizer_finset'.1 ?_⟩
  exact (isCoset_coe (stabilizer _ (S a))).hull_subset (fun g hg => mem_stabilizer_finset'.2 (h g hg))
    (subset_hull_generators (C := (G a : Set (Perm (V a)))) hg)

variable [∀ a, Fintype (X a)]

theorem PDec.card_orb_le {n : α → ℕ} (act : PAct e V X) (hG : PTime e G) (hp : PTime e p) (hn : PTime e n) :
    PDec e fun a => (orb (G a) (p a)).card ≤ n a :=
  (PDec.relIndex_le (H := fun a => stabilizer _ (p a)) hG
    (show PDec (ext e fun a => Perm (V a)) fun x => x.2 • p x.1 = p x.1 by polytime) hn).congr fun _ => by
      rw [card_orb_eq_relIndex]

theorem PTime.orb_of_bound (act : PAct e V X) (hG : PTime e G) (hp : PTime e p)
    (few : PBound e fun a => (orb (G a) (p a)).card) : PTime e fun a => orb (G a) (p a) := by
  classical
  obtain ⟨R, hR, reps⟩ := hG.exists_transversal (H := fun a => stabilizer _ (p a))
    (show PDec (ext e fun a => Perm (V a)) fun x => x.2 • p x.1 = p x.1 by polytime)
    (few.of_le fun _ => (card_orb_eq_relIndex ..).ge)
  refine PTime.congr (f := fun a => (R a).image (· • p a)) (by polytime) fun a => Finset.ext fun q => ?_
  rw [mem_orb, Finset.mem_image]
  refine ⟨fun ⟨g, hg, h⟩ => ?_, fun ⟨r, hr, h⟩ => ⟨r, (reps a).mem r hr, h⟩⟩
  obtain ⟨r, hr, same⟩ := (reps a).covers g hg
  exact ⟨r, hr, (inv_mul_mem_stabilizer.1 same).symm.trans h⟩

@[ptime] protected theorem PTime.orb (hX : Listed e X) (act : PAct e V X) (hG : PTime e G) (hp : PTime e p) :
    PTime e fun a => orb (G a) (p a) :=
  .orb_of_bound act hG hp ((PTime.fintypeCard hX).pbound.of_le fun _ => Finset.card_le_univ _)

@[ptime] protected theorem PTime.transporter (hX : Listed e X) (act : PAct e V X) (hC : PTime e C) (hS : PTime e S)
    (hf : PTime (ext e X) fun x => f x.1 x.2) : PTime e fun a => transporter (C a) (S a) (f a) :=
  hC.sep_of_coset (P := fun a g => ∀ p ∈ S a, g • p = f a p) (by polytime)
    (PTime.transporter_of_bound (e := Complexity.sub e fun a => IsCoset (C a)) (f := fun x => f x.1)
      (Γ := fun _ => Finset.univ) (act.pull _ ptree_sub) hC.restrict hS.restrict (by polytime) (·.2) (by polytime)
      fun _ _ _ _ _ => Finset.mem_univ _)

@[ptime] protected theorem PTime.sending (hX : Listed e X) (act : PAct e V X) (hC : PTime e C) (hp : PTime e p)
    (hq : PTime e q) : PTime e fun a => sending (C a) (p a) (q a) :=
  (PTime.transporter (f := fun a _ => q a) hX act hC hp.singleton hq.weaken).congr fun _ => by
    simp [sending, transporter]

@[ptime] protected theorem PTime.fixing (hX : Listed e X) (act : PAct e V X) (hG : PTime e G) (hS : PTime e S) :
    PTime e fun a => fixing (G a) (S a) :=
  .fixing_of_subset act hG hS (.univ hX) (fun _ => invariant_univ) fun _ => Finset.subset_univ _

end Complexity
