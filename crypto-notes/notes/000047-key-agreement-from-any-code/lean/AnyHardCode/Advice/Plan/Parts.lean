import AnyHardCode.Advice.Algorithms.Commutators
import AnyHardCode.Advice.Groups.Labels
import AnyHardCode.Advice.Groups.Support

/-! # Finding the parts of a plan

Let `N` be a normal subgroup of `H`, and let `H` act on a listed set `Δ` of cosets. We find a support, the labels that move only
this support, and one mark in each orbit of `N`. Whether these are of any use depends on `N` and `Δ`. -/

noncomputable section
namespace AnyHardCode.Advice
open Classical Complexity Equiv Finset PermGroups
open Subgroup (normalizer)
open scoped Pointwise

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {s : ∀ a, Scale (V a)} {H N : ∀ a, Subgroup (Perm (V a))} {Δ O B : ∀ a, Finset (Set (Perm (V a)))}

/-- Add points to the support for as long as its stabilizer keeps a small index. -/
theorem exists_support (hs : PTime e s) (hH : PTime e H) (hO : PTime e O) :
    ∃ B : ∀ a, Finset (Set (Perm (V a))), PTime e B ∧ ∀ a, IsSupport (s a) (H a) (O a) (B a) := by
  let Small (a) (B : Finset (Set (Perm (V a)))) := (fixing (H a) B).relIndex (H a) ≤ (s a).bound 12
  have test : PDec (ext e fun a => Finset (Set (Perm (V a)))) fun p => Small p.1 p.2 :=
    .relIndex_le hH.weaken (by simp only [mem_fixing]; polytime) (Scale.ptime_bound hs.weaken 12)
  obtain ⟨_, polynomial, short⟩ := SmallIf.list hO.card.pbound (.mem hO.sorted)
  have subsets : SmallIf e fun a B => B ⊆ O a ∧ Small a B :=
    ⟨_, polynomial, fun a B valid => short a (sorted B) (by simpa using ⟨card_le_card valid.1, valid.1⟩)⟩
  obtain ⟨B, hB, stuck⟩ := subsets.local_search (fun _ => ∅) (fun a B => {B' ∈ (O a \ B).image (insert · B) | Small a B'})
    (fun a B => #(O a \ B)) (by polytime) (by polytime) (PTime.pbound (by polytime))
    (fun a => by simpa [Small] using (s a).bound_pos.nat_succ_le) fun a B valid B' move => by
      obtain ⟨⟨p, new, rfl⟩, small⟩ := (mem_filter.1 move).imp_left mem_image.1
      exact ⟨⟨insert_subset (mem_sdiff.1 new).1 valid.1, small⟩, sdiff_insert (O a) B p ▸ card_erase_lt_of_mem new⟩
  refine ⟨B, hB, fun a => ⟨(stuck a).1, fun B' ⟨inside, small⟩ above p mem => by_contra fun new => ?_⟩⟩
  exact filter_eq_empty_iff.1 (stuck a).2 (mem_image_of_mem _ (mem_sdiff.2 ⟨inside mem, new⟩))
    ((relIndex_mono (fixing_mono le_rfl (insert_subset mem above)) le_rfl).trans small)

/-- The labels are the commutators of unbounded depth among the elements of `N` that move only `B`. -/
theorem exists_labels (hs : PTime e s) (hN : PTime e N) (hΔ : PTime e Δ) (hB : PTime e B) (le : ∀ a, N a ≤ H a)
    (normal : ∀ a, H a ≤ normalizer (N a)) (invariant : ∀ a, Invariant (H a) (Δ a))
    (index : ∀ a, (fixing (H a) (B a)).relIndex (H a) ≤ (s a).bound 12) :
    ∃ Λ : ∀ a, Finset (Perm (V a)), PTime e Λ ∧ ∀ a, AreLabels (s a) (H a) (fixing (N a) (Δ a)) (fixing (H a) (B a)) (Λ a) ∧
      (∀ t ∈ Λ a, t ∈ N a) ∧ (Group.IsSolvable (fixing (N a) (Δ a)) → ¬Group.IsSolvable (fixing (N a) (Δ a \ B a)) →
        ∃ t ∈ Λ a, t ∉ fixing (N a) (Δ a)) := by
  have acts (a) := (invariant a).mono (le a)
  have kernel (a) := le_normalizer_kernel (le a) (normal a) (invariant a)
  have small (a) := (relIndex_kernel_le (Δ := Δ a) (le a)).trans (index a)
  obtain ⟨Λ, hΛ, deep⟩ := exists_commutators (.fixing_of_invariant .cosets hN hΔ acts)
    (.fixing_of_subset .cosets hN (hΔ.sdiff hB) hΔ acts fun _ => sdiff_subset)
    (fun a => fixing_le.trans ((le a).trans (kernel a))) (Scale.pbound hs 12 small)
  refine ⟨Λ, hΛ, fun a => ?_⟩
  obtain ⟨few, closed, moves⟩ := deep a
  obtain ⟨supported, commutator⟩ := forall₂_and.1 closed
  have inside (t) (label : t ∈ Λ a) : t ∈ N a := fixing_le (supported t label)
  refine ⟨?_, inside, moves⟩
  exact
    { kernel_le := fixing_le.trans (le a), normal := kernel a, le := fixing_le, index := index a, commutator
      few := few.trans (small a)
      mem := fun t label => le a (inside t label)
      commute := fun t label _ => commutator_mem_fixing (le a) (normal a) (invariant a) (supported t label) }

/-- Mark the first point of each orbit. -/
theorem exists_marks (hN : PTime e N) (hΔ : PTime e Δ) (invariant : ∀ a, Invariant (N a) (Δ a)) :
    ∃ θ : ∀ a, Finset (Set (Perm (V a))), PTime e θ ∧ ∀ a, OnePerOrbit (N a) (Δ a) (θ a) := by
  have orbits := hΔ.sorted.map_of_mem (f := fun a => orb (N a)) <| .orb_of_bound .cosets hN.weaken.restrict PTime.var.restrict
    (hΔ.weaken.restrict.card.pbound.of_le fun p => card_le_card ((invariant _).orb_subset (mem_sorted.1 p.2)))
  have firsts := orbits.map (f := fun _ O => (sorted O).headD ∅) (have := hN.coeSubgroup.points; by polytime)
  refine ⟨_, .finset_of_list _ firsts ?_, fun a => onePerOrbit_image (invariant a) (fun O => (sorted O).headD ∅) fun p => ?_⟩
  · simp
  · obtain ⟨first, _, list⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_sorted.2 (mem_orb_self (G := N a) (p := p))))
    simp [← mem_sorted, list]

end AnyHardCode.Advice
