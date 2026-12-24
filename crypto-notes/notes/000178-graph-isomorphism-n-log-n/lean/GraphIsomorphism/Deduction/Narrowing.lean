import GraphIsomorphism.Deduction.Calls
import GraphIsomorphism.Deduction.Meet
import GraphIsomorphism.Deduction.Relation

/-!
# Keeping one coset

The end of the proof of Theorem 10.2: from a coset of permutations of `Γ` that has lost a 3-cycle to a coset of a proper
subgroup of `G`.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise Deduction

/-- The coset `M` permutes the parts, contains what the isomorphisms induce on `Γ`, and has lost a 3-cycle. -/
structure Deduction.Confines {V Ω X L : Type} [MulAction (Perm V) Ω] [DecidableEq X] [MulAction (Perm V) X]
    (I : Instance V Ω L) (parts : Finset (Finset X)) (M : Set (Perm {z // z ∈ ground parts})) : Prop where
  coset : IsCoset M
  permutes : ∀ σ ∈ M, σ • partition parts = partition parts
  contains : ∀ g ∈ I.solution, restrictTo (ground parts) g ∈ M
  loses : ∃ Δ ∈ partition parts, ∃ c, IsCycleIn Δ c ∧ ∀ σ ∈ M, σ * c ∉ M

/-- The elements `C` of `G` that induce an element of `M` form a coset. Its group contains the kernel, and is not all of
`G`, because `G` induces the 3-cycle that `M` has lost. -/
theorem Deduction.Confines.narrows {V Ω X L : Type} [MulAction (Perm V) Ω] [DecidableEq X] [MulAction (Perm V) X]
    {I : Instance V Ω L} {parts : Finset (Finset X)} {M} (h : Confines I parts M) (giant : IsGiantOn I.group parts)
    {C : Set (Perm V)} (mem : ∀ g, g ∈ C ↔ g ∈ I.group ∧ restrictTo (ground parts) g ∈ M) {g : Perm V} (hg : g ∈ C) :
    Narrows I (ground parts) g (groupOf C) := by
  have inv := invariant_ground giant.invariant
  have coset : IsCoset C :=
    (Set.ext mem : C = {g | _}) ▸ (isCoset_coe I.group).preimage (inv.isCosetHom fun _ h => h) h.coset
  obtain ⟨inG, inM⟩ := (mem g).1 hg
  have group {k} (hk : k ∈ I.group) :
      k ∈ groupOf C ↔ restrictTo (ground parts) g * restrictTo (ground parts) k ∈ M := by
    rw [← inv.restrictTo_mul inG hk, ← and_iff_right (b := _ ∈ M) (mul_mem inG hk), ← mem, coset.mem_iff hg,
      inv_mul_cancel_left]
  have le : groupOf C ≤ I.group := groupOf_le fun a ha b hb => mul_mem (inv_mem ((mem a).1 ha).1) ((mem b).1 hb).1
  refine ⟨inG, lt_of_le_of_ne le fun all => ?_, fun k hk => ?_,
    fun σ hσ => inv_mul_mem_groupOf hg ((mem σ).2 ⟨hσ.1, h.contains σ hσ⟩)⟩
  · obtain ⟨Δ, hΔ, c, hc, lost⟩ := h.loses
    obtain ⟨k, hk, eq⟩ := cycle_mem_induced giant Δ hΔ c hc
    exact lost _ inM ((inv.restrictTo_eq_iff hk).2 eq ▸ (group hk).1 (all.ge hk))
  · obtain ⟨hk, fixes⟩ := mem_fixing.1 hk
    rwa [group hk, (inv.restrictTo_eq_iff (σ := 1) hk).2 fun z => (fixes z z.2).symm, mul_one]

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω X L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)]
  [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {parts : ∀ a, Finset (Finset (X a))} {D unit meet : α → ℕ}

omit [∀ a, DecidableEq (Ω a)] in
/-- Keep the elements of `G` that induce an element of `M`. If there are none, there is no isomorphism. -/
theorem GiantCase.narrow (h : GiantCase O e I parts D unit) {M : ∀ a, Set (Perm {z // z ∈ ground (parts a)})}
    (hM : PTime e M) (confines : ∀ a, Confines (I a) (parts a) (M a))
    (intersects : Intersects O e (fun a => {z // z ∈ ground (parts a)}) (fun a => (2 * #(parts a)).factorial) meet) :
    Finds O e meet fun a => Sum.elim (fun C : Set (Perm (V a)) => C = (I a).solution)
      fun C : Perm (V a) × Subgroup (Perm (V a)) => Narrows (I a) (ground (parts a)) C.1 C.2 := by
  have hI := h.ptime_instance
  have hparts := h.ptime_parts
  have act := h.action
  have inv (a) := invariant_ground (h.giant a).invariant
  -- Intersect `M` with the group that `G` induces on `Γ`,
  have common := intersects.meet (parts := fun a => partition (parts a))
    (H := fun a => induced (I a).group (ground (parts a))) (by polytime)
    (.induced act (by polytime) (ptime_ground hparts) inv) hM (fun a => (h.giant a).separate.partition)
    (fun _ => mem_ground_partition) (fun a => by rw [card_partition])
    (fun a => invariant_partition (h.giant a).invariant) (fun a => evenPerms_le_iff.2 (cycle_mem_induced (h.giant a)))
    (fun a => (confines a).coset) fun a => (confines a).permutes
  -- and take the preimage in `G`.
  have kept : Finds O e meet fun a (C : Set (Perm (V a))) =>
      ∀ g, g ∈ C ↔ g ∈ (I a).group ∧ restrictTo (ground (parts a)) g ∈ M a := by
    refine (common.finds (P := fun a E => E = M a ∩ induced (I a).group (ground (parts a))) fun _ => rfl).finish
      (fun a E => {g | g ∈ (I a).group ∧ restrictTo (ground (parts a)) g ∈ E})
      (.preimage_restrictTo (by polytime) (by polytime) (by polytime) (by polytime) (fun _ => inv _)
        (fun p => p.2 ▸ (confines _).coset.inter (isCoset_coe _)) fun p => p.2.subset.trans Set.inter_subset_right) ?_
    rintro a _ rfl g
    exact and_congr_right fun hg => and_iff_left ⟨g, hg, restrictTo_apply (inv a g hg)⟩
  classical
  refine kept.finish (fun _ C => if C.Nonempty then .inr (pick C, groupOf C) else .inl C) (by polytime)
    fun a C mem => ?_
  split
  next nonempty => exact (confines a).narrows (h.giant a) mem (pick_mem nonempty)
  next empty =>
    exact Set.ext fun g => iff_of_false (fun hg => empty ⟨g, hg⟩) fun hg =>
      empty ⟨g, (mem g).2 ⟨hg.1, (confines a).contains g hg⟩⟩

end GraphIsomorphism
