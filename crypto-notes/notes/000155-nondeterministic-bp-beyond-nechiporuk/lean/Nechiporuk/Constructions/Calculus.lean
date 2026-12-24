import Nechiporuk.Constructions.Fragments

/-!
# Building programs

`Builds A B s` says that nodes for `B` can be added to nodes for `A` at a cost of `s` labelled edges. With the rules in
this file, a construction need only say what its nodes compute. `Builds.exists_program` and `Builds.exists_network` then
give the graph.
-/

noncomputable section

namespace Nechiporuk

open Finset Classical

variable {ι β I : Type} [Fintype I] {A A' B B' C : Set (Counts ι β)} {s t : ℕ}

/-- Any unfinished network that computes `A` can be extended, with at most `s` more labelled edges, to compute `B` as
well. -/
def Builds (A B : Set (Counts ι β)) (s : ℕ) : Prop :=
  ∀ F : Fragment ι β, A ⊆ Set.range F.counts →
    ∃ F' : Fragment ι β, Set.range F.counts ⊆ Set.range F'.counts ∧ B ⊆ Set.range F'.counts ∧ F'.size ≤ F.size + s

namespace Builds

theorem of_subset (h : B ⊆ A) : Builds A B 0 := fun F hA => ⟨F, subset_rfl, h.trans hA, le_rfl⟩

theorem of_mem {f : Counts ι β} (h : f ∈ A) : Builds A {f} 0 := of_subset (Set.singleton_subset_iff.2 h)

theorem mono (h : Builds A B s) (le : s ≤ t) : Builds A B t := fun F hA =>
  have ⟨F', old, new, size⟩ := h F hA
  ⟨F', old, new, by omega⟩

theorem congr {f g : Counts ι β} (h : Builds A {f} s) (eq : ∀ x, f x = g x) : Builds A {g} s := funext eq ▸ h

/-- One construction after another. -/
theorem trans (first : Builds A B s) (second : Builds B C t) : Builds A C (s + t) := fun F hA =>
  have ⟨F', old, hB, size⟩ := first F hA
  have ⟨F'', old', hC, size'⟩ := second F' hB
  ⟨F'', old.trans old', hC, by omega⟩

/-- Two constructions side by side. -/
theorem union (first : Builds A B s) (second : Builds A C t) : Builds A (B ∪ C) (s + t) := fun F hA =>
  have ⟨F', old, hB, size⟩ := first F hA
  have ⟨F'', old', hC, size'⟩ := second F' (hA.trans old)
  ⟨F'', old.trans old', Set.union_subset (hB.trans old') hC, by omega⟩

theorem iUnion {B : I → Set (Counts ι β)} {s : I → ℕ} (h : ∀ i, Builds A (B i) (s i)) : Builds A (⋃ i, B i) (∑ i, s i) := by
  suffices ∀ J : Finset I, Builds A (⋃ i ∈ J, B i) (∑ i ∈ J, s i) by simpa using this univ
  intro J
  induction J using Finset.induction with
  | empty => exact of_subset (by simp)
  | insert i J hi ih => simpa [sum_insert hi] using (h i).union ih

/-- One construction for each member of a family. -/
theorem range {f : I → Counts ι β} (h : ∀ i, Builds A {f i} s) : Builds A (Set.range f) (Fintype.card I * s) := by
  simpa using iUnion h

/-! ## New nodes -/

/-- A new node, with an edge labelled `label i` to a node for each `f i`. -/
theorem node (label : I → Label ι) {f : I → Counts ι β} (mem : ∀ i, f i ∈ A) :
    Builds A {fun x => ∑ i, if Consistent x (label i) then f i x else 0} (∑ i, if (label i).isSome then 1 else 0) := by
  intro F hA
  choose head computes using fun i => hA (mem i)
  obtain rfl := funext computes
  exact ⟨F.addNode label head, Set.range_subset_iff.2 fun u => ⟨some u, rfl⟩, Set.singleton_subset_iff.2 ⟨none, rfl⟩,
    (Fintype.sum_sum_type _).le⟩

/-- Unlabelled edges are free. -/
theorem sum {f : I → Counts ι β} (mem : ∀ i, f i ∈ A) : Builds A {fun x => ∑ i, f i x} 0 := by
  simpa using node (fun _ => none) mem

/-- The edge to `f i` tests that the variable `var i` has the value `bit i`. -/
theorem tests (var : I → ι) (bit : I → Bool) {f : I → Counts ι β} (mem : ∀ i, f i ∈ A) :
    Builds A {fun x => ∑ i, if x (var i) = bit i then f i x else 0} (Fintype.card I) := by
  simpa using node (fun i => some (var i, bit i)) mem

/-! ## The finished graph -/

/-- **A construction with one exit gives a branching program.** The exit computes the constant 1. -/
theorem exists_program {f : Counts ι Unit} (h : Builds {1} {f} s) :
    ∃ G : Network ι, G.Acyclic ∧ G.size ≤ s ∧ ∀ x, G.pathCount x = f x () := by
  obtain ⟨F, -, computes, size⟩ := h (.initial ι Unit) (Set.singleton_subset_iff.2 ⟨(), funext₂ fun _ _ => ite_eq_left rfl⟩)
  rw [Fragment.size_initial, zero_add] at size
  obtain ⟨source, rfl⟩ := computes rfl
  refine ⟨F.network source fun _ => none, Fragment.acyclic_network, Fragment.size_network.trans_le size, fun x => ?_⟩
  simpa using Fragment.pathCount_network (Network.acyclic_subgraph (F.acyclic_network (source := source)) x) 1 fun _ => rfl

/-- **A construction with several exits gives a network.** The exit `none` is the sink, and the exit `some r` leads back to
the node for `back r`. If the exits can be ranked at an input, then it has no cycle, and its accepting paths are counted by
any solution `z` of the equations for the exits. -/
theorem exists_network {R : Type} [Fintype R] {f : Counts ι (Option R)} {back : R → Counts ι (Option R)}
    (h : Builds (Set.range exit) ({f} ∪ Set.range back) s) :
    ∃ G : Network ι, G.size ≤ s ∧ ∀ x (rank z : Option R → ℕ), (∀ r b, back r x b ≠ 0 → rank b < rank r) →
      z none = 1 → (∀ r : R, z r = ∑ b, back r x b * z b) →
        (G.subgraph x).Acyclic ∧ G.pathCount x = ∑ b, f x b * z b := by
  obtain ⟨F, -, computes, size⟩ := h (.initial ι _) subset_rfl
  rw [Fragment.size_initial, zero_add] at size
  choose target leads using fun r => computes (.inr ⟨r, rfl⟩)
  obtain rfl := funext leads
  obtain ⟨source, rfl⟩ := computes (.inl rfl)
  refine ⟨F.network source (Option.map target), Fragment.size_network.trans_le size, fun x rank z lower sink solves => ?_⟩
  have acyclic : ((F.network source (Option.map target)).subgraph x).Acyclic :=
    Fragment.acyclic_subgraph_network rank (by rintro (_ | r) _ b ⟨⟩; exact lower r b)
  exact ⟨acyclic, Fragment.pathCount_network acyclic z (Option.forall.2 ⟨sink, solves⟩)⟩

end Builds

end Nechiporuk
