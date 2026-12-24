import AnyHardCode.Advice.Algorithms.Solvable
import AnyHardCode.Advice.Groups.Support

/-! # The lowest layer that is not solvable

Starting from `H`, we pass to the commutator subgroup, or to the kernel on the cosets of a candidate, for as long as this gives
a smaller group that is still not solvable. What remains is perfect, and wherever it moves some coset its kernel is solvable. It
takes the place of the group `S₀` of Lemma 11.10. -/

noncomputable section
namespace AnyHardCode.Advice
open Classical Complexity Equiv Finset PermGroups
open Subgroup (normalizer)
open scoped Pointwise

section
variable {V : Type} [Fintype V] [DecidableEq V] {s : Scale V} {H N A K : Subgroup (Perm V)}

/-- The kernels of small index that come from the action of one local subgroup on the cosets of another. -/
def smallKernels (s : Scale V) (H : Subgroup (Perm V)) : Finset (Subgroup (Perm V)) :=
  {K ∈ (locals H ×ˢ locals H).image fun L => fixing L.1 (cosets L.1 L.2) | K.relIndex H ≤ s.bound 12}

/-- The list of all candidates. -/
def candidates (s : Scale V) (H : Subgroup (Perm V)) : Finset (Subgroup (Perm V)) := (smallKernels s H).biUnion (between · H)

@[simp] theorem mem_candidates : A ∈ candidates s H ↔ IsCandidate s H A := by
  simp only [candidates, smallKernels, mem_biUnion, mem_between, mem_filter, mem_image, Prod.exists, mem_product, mem_locals]
  grind [IsCandidate]

theorem IsCandidate.le : IsCandidate s H A → A ≤ H := fun ⟨_, _, _, _, _, _, le⟩ => le

theorem IsCandidate.relIndex_le : IsCandidate s H A → A.relIndex H ≤ s.bound 12 := fun ⟨_, _, _, _, small, above, _⟩ =>
  (relIndex_mono above le_rfl).trans small

/-- The groups to which the search may pass from `N`. -/
def lowerLayers (s : Scale V) (H N : Subgroup (Perm V)) : Finset (Subgroup (Perm V)) :=
  insert ⁅N, N⁆ ((candidates s H).image fun A => fixing N (cosets H A))

theorem lowerLayers_normal (le : N ≤ H) (normal : H ≤ normalizer N) : ∀ K ∈ lowerLayers s H N, K ≤ N ∧ H ≤ normalizer K := by
  simp only [lowerLayers, forall_mem_insert, forall_mem_image]
  exact ⟨⟨N.commutator_le_self, le_normalizer_commutator normal⟩,
    fun _ _ => ⟨fixing_le, le_normalizer_kernel le normal invariant_cosets⟩⟩

/-- A perfect normal subgroup of `H`, with a solvable kernel on the cosets of each candidate that does not contain it. -/
structure IsLayer (s : Scale V) (H N : Subgroup (Perm V)) : Prop where
  le : N ≤ H
  normal : H ≤ normalizer N
  nontrivial : N ≠ ⊥
  perfect : ⁅N, N⁆ = N
  solvable : ∀ A, IsCandidate s H A → ¬N ≤ A → Group.IsSolvable (fixing N (cosets H A))

/-- Where the search ends, it has found such a layer. -/
theorem isLayer_of_stuck (le : N ≤ H) (normal : H ≤ normalizer N) (nonsolvable : ¬Group.IsSolvable N)
    (stuck : ∀ K ∈ lowerLayers s H N, K ≠ N → Group.IsSolvable K) : IsLayer s H N := by
  simp only [lowerLayers, forall_mem_insert, forall_mem_image, mem_candidates] at stuck
  exact ⟨le, normal, fun trivial => nonsolvable (trivial ▸ inferInstance),
    by_contra fun proper => nonsolvable (isSolvable_of_commutator (stuck.1 proper)),
    fun A candidate moves => stuck.2 candidate fun all => moves (all ▸ fixing_cosets_le)⟩

attribute [irreducible] smallKernels candidates lowerLayers

end

/-! ## The search -/

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {s : ∀ a, Scale (V a)} {H N A : ∀ a, Subgroup (Perm (V a))}

theorem ptime_fixing_cosets (hs : PTime e s) (hH : PTime e H) (hN : PTime e N) (hA : PTime e A) (le : ∀ a, N a ≤ H a)
    (index : ∀ a, (A a).relIndex (H a) ≤ (s a).bound 12) : PTime e fun a => fixing (N a) (cosets (H a) (A a)) :=
  .fixing_of_invariant .cosets hN (ptime_cosets hH hA (Scale.pbound hs 12 index)) fun a => invariant_cosets.mono (le a)

theorem ptime_smallKernels (hs : PTime e s) (hH : PTime e H) : PTime e fun a => smallKernels (s a) (H a) := by
  have pairs := ((ptime_locals hs hH).sprod (ptime_locals hs hH)).sorted
  have kernels := pairs.map_of_mem (f := fun _ L => fixing L.1 (cosets L.1 L.2)) <|
    ptime_fixing_cosets hs.weaken.restrict (by polytime) (by polytime) (by polytime) (fun _ => le_rfl) fun ⟨⟨a, L⟩, mem⟩ => by
      obtain ⟨first, second⟩ : IsLocal (H a) L.1 ∧ IsLocal (H a) L.2 := by simpa using mem
      grw [relIndex_mono le_rfl first.le, second.relIndex_le (s a), ← Scale.bound_one]
      exact (s a).bound_mono (by norm_num)
  unfold smallKernels
  exact .finsetFilter (.finset_of_list _ kernels (by simp))
    (.relIndex_le hH.weaken (by polytime) (Scale.ptime_bound hs.weaken 12))

theorem ptime_candidates (hs : PTime e s) (hH : PTime e H) : PTime e fun a => candidates (s a) (H a) := by
  have above := (ptime_smallKernels hs hH).sorted.flatMap_of_mem (f := fun a K => sorted (between K (H a))) <| .sorted <|
    ptime_between hs.weaken.restrict (by polytime) hH.weaken.restrict fun ⟨_, mem⟩ => by
      rw [mem_sorted, smallKernels, mem_filter] at mem
      exact mem.2
  exact .finset_of_list _ above (by simp [candidates])

theorem ptime_lowerLayers (hs : PTime e s) (hH : PTime e H) (hN : PTime e N) (le : ∀ a, N a ≤ H a) :
    PTime e fun a => lowerLayers (s a) (H a) (N a) := by
  have kernels := (ptime_candidates hs hH).sorted.map_of_mem (f := fun a A => fixing (N a) (cosets (H a) A)) <|
    ptime_fixing_cosets hs.weaken.restrict hH.weaken.restrict hN.weaken.restrict (by polytime) (fun _ => le _) fun p =>
      (mem_candidates.1 (mem_sorted.1 p.2)).relIndex_le
  unfold lowerLayers
  exact (ptime_commutator hN).insert (.finset_of_list _ kernels (by simp))

/-- **Every group that is not solvable has such a layer,** and local search finds it. -/
theorem exists_layer (hs : PTime e s) (hH : PTime e H) (nonsolvable : ∀ a, ¬Group.IsSolvable (H a)) :
    ∃ N : ∀ a, Subgroup (Perm (V a)), PTime e N ∧ ∀ a, IsLayer (s a) (H a) (N a) := by
  have points := hH.coeSubgroup.points
  obtain ⟨N, hN, stuck⟩ := SmallIf.local_search (.of_bounded (.subgroups points))
    (P := fun a (N : Subgroup (Perm (V a))) => N ≤ H a ∧ H a ≤ normalizer N ∧ ¬Group.IsSolvable N) H
    (fun a N => {K ∈ lowerLayers (s a) (H a) N | K ≠ N ∧ ¬Group.IsSolvable K}) (fun _ N => Nat.log 2 (Nat.card N)) hH
    (.finsetFilter (ptime_lowerLayers hs.weaken.restrict hH.weaken.restrict PTime.var.restrict fun p => p.2.1) (by polytime))
    (.of_le (n := fun a => Fintype.card (V a) ^ 2) (PTime.pbound (by polytime)) fun a => log_card_le (H a))
    (fun a => ⟨le_rfl, Subgroup.le_normalizer, nonsolvable a⟩) fun a N ⟨le, normal, _⟩ K move => by
      obtain ⟨mem, proper, nonsolvable⟩ := mem_filter.1 move
      obtain ⟨below, normal⟩ := lowerLayers_normal le normal K mem
      exact ⟨⟨below.trans le, normal, nonsolvable⟩, log_card_lt (below.lt_of_ne proper)⟩
  refine ⟨N, hN, fun a => ?_⟩
  obtain ⟨⟨le, normal, nonsolvable⟩, stuck⟩ := stuck a
  exact isLayer_of_stuck le normal nonsolvable (by simpa using stuck)

end AnyHardCode.Advice
