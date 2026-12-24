import AnyHardCode.Advice.Groups.DirectFactors
import AnyHardCode.Advice.Groups.Fixing

/-! # The support of the labels

The labels will be elements of `N` that move only the cosets in some set `B`. Up to the kernel, they commute with whatever fixes
`B`. So we want a set that supports a group that is not solvable, although its stabilizer has small index. A whole orbit of `N`
will do if the action on it is small. If it is a giant, five points are enough. -/

namespace AnyHardCode.Advice
open Equiv Finset PermGroups
open Subgroup (normalizer)
open scoped Pointwise commutatorElement

section
variable {G Z : Type} [Group G] [MulAction G Z] {H N T : Subgroup G} {Δ B : Finset Z} {t m : G}

theorem le_normalizer_kernel (le : N ≤ H) (normal : H ≤ normalizer N) (invariant : Invariant H Δ) :
    H ≤ normalizer (fixing N Δ) := by
  rw [← fixing_inf le]
  exact (le_inf (le_normalizer_fixing le_rfl invariant) normal).trans Subgroup.inf_normalizer_le_normalizer_inf

variable [DecidableEq Z]

/-- Permutations with disjoint supports commute. -/
theorem commutator_mem_fixing (le : N ≤ H) (normal : H ≤ normalizer N) (invariant : Invariant H Δ)
    (ht : t ∈ fixing N (Δ \ B)) (hm : m ∈ fixing H B) : ⁅t, m⁆ ∈ fixing N Δ := by
  have disjoint : (invariant.toPermHom ⟨t, le ht.1⟩).Disjoint (invariant.toPermHom ⟨m, hm.1⟩) := fun p => by
    simp only [Invariant.toPermHom, MonoidHom.mk'_apply, Subtype.ext_iff, restrictTo_apply (invariant _ (le ht.1)),
      restrictTo_apply (invariant _ hm.1)]
    exact (em' (p.1 ∈ B)).imp (fun outside => (mem_fixing.1 ht).2 _ (mem_sdiff.2 ⟨p.2, outside⟩)) ((mem_fixing.1 hm).2 _)
  have fixes := invariant.ker_toPermHom.le ((map_commutatorElement ..).trans disjoint.commute.commutator_eq)
  exact ⟨Subgroup.commutator_le.1 (Subgroup.le_normalizer_iff_commutator_le_left.1 normal) t ht.1 m hm.1, fixes.2⟩

/-- Up to the kernel, an element that moves only `B` is determined by what it does there. -/
theorem relIndex_kernel_le [Finite G] (le : N ≤ H) : (fixing N Δ).relIndex (fixing N (Δ \ B)) ≤ (fixing H B).relIndex H := calc
  _ ≤ (fixing H B ⊓ fixing N (Δ \ B)).relIndex (fixing N (Δ \ B)) :=
    relIndex_mono (fun g => by simp only [Subgroup.mem_inf, mem_fixing, mem_sdiff]; grind) le_rfl
  _ = (fixing H B).relIndex (fixing N (Δ \ B)) := Subgroup.inf_relIndex_right ..
  _ ≤ _ := relIndex_mono le_rfl (fixing_le.trans le)

/-- A solvable group induces no perfect group of permutations but the trivial one. -/
theorem not_isSolvable_of_le_induced {P : Subgroup (Perm B)} [Group.IsPerfect P] [Nontrivial P] (le : P ≤ induced T B) :
    ¬Group.IsSolvable T := fun _ => by
  have invariant : Invariant (T ⊓ MulAction.stabilizer G B) B := invariant_iff_le_stabilizer.2 inf_le_right
  have inside : P ≤ invariant.toPermHom.range := fun σ mem =>
    let ⟨g, hg, induces⟩ := le mem
    invariant.range_toPermHom ▸ ⟨g, ⟨hg, MulAction.mem_stabilizer_finset'.2 fun p hp => induces ⟨p, hp⟩ ▸ (σ _).2⟩, induces⟩
  have := isSolvable_of_le (N := T ⊓ MulAction.stabilizer G B) inf_le_left
  have := Group.isSolvable_of_surjective invariant.toPermHom.rangeRestrict_surjective
  exact Group.IsPerfect.not_isSolvable P (isSolvable_of_le inside)

/-- In particular, it cannot imitate a perfect group that moves some point. -/
theorem not_isSolvable_of_imitates (invariant : Invariant N B) (perfect : ⁅N, N⁆ = N) (moves : ¬N ≤ fixing N B)
    (le : induced N B ≤ induced T B) : ¬Group.IsSolvable T := by
  have := Subgroup.isPerfect_iff.2 perfect
  have := Group.IsPerfect.range invariant.toPermHom
  have : Nontrivial invariant.toPermHom.range := by
    rwa [Subgroup.nontrivial_iff_ne_bot, Ne, MonoidHom.range_eq_bot_iff, ← MonoidHom.ker_eq_top_iff, invariant.ker_toPermHom,
      Subgroup.subgroupOf_eq_top]
  exact not_isSolvable_of_le_induced (invariant.range_toPermHom.trans_le le)

end

open Classical

variable {V : Type} [Fintype V] {s : Scale V} {H N A : Subgroup (Perm V)} {O B : Finset (Set (Perm V))}

/-- A giant can permute some of its points evenly while the others stand still. -/
theorem IsGiant.alternating_part (giant : IsGiant s N O) (subset : B ⊆ O) :
    alternatingGroup B ≤ induced (fixing N (O \ B)) B := by
  intro σ even
  let ι : B ↪ O := Subtype.impEmbedding _ _ fun _ mem => subset mem
  obtain ⟨n, hn, induces⟩ := giant.alternating (x := σ.viaFintypeEmbedding ι) (by simpa using even)
  refine ⟨n, mem_fixing.2 ⟨hn, fun p other => ?_⟩, fun p => ?_⟩
  · obtain ⟨mem, outside⟩ := mem_sdiff.1 other
    rw [← induces ⟨p, mem⟩, σ.viaFintypeEmbedding_apply_notMem_range]
    rintro ⟨q, ⟨⟩⟩
    exact outside q.2
  · exact (congrArg Subtype.val (σ.viaFintypeEmbedding_apply_image ι p)).symm.trans (induces _)

/-- A *support* is a maximal subset of `O` whose stabilizer has small index. -/
def IsSupport (s : Scale V) (H : Subgroup (Perm V)) (O : Finset (Set (Perm V))) : Finset (Set (Perm V)) → Prop :=
  Maximal fun B => B ⊆ O ∧ (fixing H B).relIndex H ≤ s.bound 12

theorem IsSupport.subset (support : IsSupport s H O B) : B ⊆ O := support.1.1

theorem IsSupport.index (support : IsSupport s H O B) : (fixing H B).relIndex H ≤ s.bound 12 := support.1.2

variable [DecidableEq V]

/-- Among the cosets of a local subgroup, any five have a stabilizer of small index. -/
theorem IsSupport.five_le (support : IsSupport s H O B) (isLocal : IsLocal H A) (subset : O ⊆ cosets H A) (large : 5 ≤ #O) :
    5 ≤ #B := by
  by_contra! few
  obtain ⟨B', above, inside, five⟩ := exists_subsuperset_card_eq support.subset few.le large
  have small : (fixing H B').relIndex H ≤ s.bound 12 := calc
    _ ≤ s.bound 1 ^ 5 := by
      grw [relIndex_fixing_le invariant_cosets (inside.trans subset), five, isLocal.card_cosets_le s le_rfl, s.bound_one]
    _ ≤ s.bound 1 ^ s.ω ^ 11 := Nat.pow_le_pow_right s.bound_pos (by grw [← s.large]; norm_num)
    _ = _ := s.bound_pow
  exact few.ne (support.eq_of_le ⟨inside, small⟩ above ▸ five)

/-- **The elements of `N` that move only the support form a group that is not solvable.** -/
theorem IsSupport.not_isSolvable (support : IsSupport s H (cosets N A) B) (acts : ActsSemisimply H N A)
    (cases : (fixing H (cosets N A)).relIndex H ≤ s.bound 12 ∨ IsLocal H A ∧ IsGiant s N (cosets N A)) :
    ¬Group.IsSolvable (fixing N (cosets H A \ B)) := by
  -- The other orbits are no obstacle.
  have separately : induced (fixing N (cosets N A \ B)) B ≤ induced (fixing N (cosets H A \ B)) B := by
    rintro σ ⟨n, hn, induces⟩
    obtain ⟨u, hu, agrees⟩ := acts.exists_only_there le_rfl N.le_normalizer acts.moves hn.1
    refine ⟨u, ?_, fun p => (induces p).trans (agrees _ (support.subset p.2)).symm⟩
    simp only [mem_fixing, mem_sdiff] at hn hu ⊢
    grind
  obtain small | ⟨isLocal, giant⟩ := cases
  · obtain rfl := support.eq_of_le ⟨subset_rfl, small⟩ support.subset
    exact not_isSolvable_of_imitates invariant_cosets acts.perfect (fun fixes => acts.moves (fixes.trans fixing_cosets_le))
      (by simpa using separately)
  · have five : 5 ≤ Nat.card B := by
      simpa using support.five_le isLocal (cosets_mono acts.le) (by linarith [s.seven_le, giant.large])
    have := Group.isPerfect_def.2 (commutator_alternatingGroup_eq_top five)
    have := alternatingGroup.nontrivial_of_three_le_card (α := B) (by omega)
    exact not_isSolvable_of_le_induced ((giant.alternating_part support.subset).trans separately)

end AnyHardCode.Advice
