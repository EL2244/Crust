import AnyHardCode.Advice.Groups.Labels
import AnyHardCode.Advice.Groups.LocalActions

/-! # The cosets of the first line

The first line claims a symmetry in every coset of certain subgroups: `M` itself, the kernel of each small action of `M`, and
the stabilizers of few points in each giant. All of these have quasi-polynomial index. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

section
variable {V : Type} [Fintype V] [DecidableEq V] {s : Scale V} {H R M : Subgroup (Perm V)} {Λ : Finset (Perm V)}
  {B : Finset (Set (Perm V))} {g : Perm V}

namespace LocalAction
variable {a : LocalAction s M}

open Classical in
/-- The sets of points whose stabilizers occur in the first line. -/
def probes (a : LocalAction s M) : Finset (Finset (Set (Perm V))) :=
  if IsGiant s a.group a.points then univ.biUnion fun k : Fin (s.ω ^ 8 + 1) => a.points.powersetCard k else {a.points}

theorem mem_probes_of_isGiant (giant : IsGiant s a.group a.points) : B ∈ a.probes ↔ B ⊆ a.points ∧ #B ≤ s.ω ^ 8 := by
  simp [probes, giant, Fin.exists_iff]

theorem mem_probes_of_small (small : ¬IsGiant s a.group a.points) : B ∈ a.probes ↔ B = a.points := by simp [probes, small]

theorem subset_of_mem_probes (mem : B ∈ a.probes) : B ⊆ a.points := by
  by_cases giant : IsGiant s a.group a.points
  exacts [((mem_probes_of_isGiant giant).1 mem).1, ((mem_probes_of_small giant).1 mem).subset]

theorem relIndex_probe (mem : B ∈ a.probes) : (fixing a.group B).relIndex M ≤ s.bound 12 := by
  by_cases giant : IsGiant s a.group a.points
  · obtain ⟨subset, few⟩ := (mem_probes_of_isGiant giant).1 mem
    calc (fixing a.group B).relIndex M = (fixing a.group B).relIndex a.group * a.group.relIndex M :=
          (Subgroup.relIndex_mul_relIndex _ _ _ fixing_le a.isLocal.le).symm
      _ ≤ (2 ^ s.ω) ^ s.ω ^ 8 * 2 ^ s.ω := by
          grw [relIndex_fixing_le a.invariant subset, a.isLocal.relIndex_le s, giant.small, few]
      _ ≤ s.bound 12 := by rw [← s.bound_one, s.bound_pow]; exact s.bound_mul_le (by norm_num) (by norm_num)
  · exact (mem_probes_of_small giant).1 mem ▸ a.small_or_giant.resolve_right giant

theorem relIndex_probe_le (labels : AreLabels s H R M Λ) (mem : B ∈ a.probes) : (fixing a.group B).relIndex H ≤ s.bound 13 := by
  grw [← Subgroup.relIndex_mul_relIndex _ _ _ (fixing_le.trans a.isLocal.le) labels.le, relIndex_probe mem, labels.index]
  exact s.bound_mul_le (by norm_num) (by norm_num)

end LocalAction

/-- The cosets of the first line. -/
def premises (s : Scale V) (H M : Subgroup (Perm V)) : Finset (Set (Perm V)) :=
  cosets H M ∪ univ.biUnion fun i : Σ a : LocalAction s M, a.probes => cosets H (fixing i.1.group i.2.1)

theorem coset_mem_premises (mem : g ∈ H) : g • (M : Set (Perm V)) ∈ premises s H M := mem_union_left _ (smul_mem_cosets mem)

theorem probe_mem_premises {a : LocalAction s M} (probe : B ∈ a.probes) (mem : g ∈ H) :
    g • (fixing a.group B : Set (Perm V)) ∈ premises s H M :=
  mem_union_right _ (mem_biUnion.2 ⟨⟨a, B, probe⟩, mem_univ _, smul_mem_cosets mem⟩)

theorem giant_mem_premises {a : LocalAction s M} (giant : IsGiant s a.group a.points) (subset : B ⊆ a.points)
    (few : #B ≤ s.ω ^ 8) (mem : g ∈ H) : g • (fixing a.group B : Set (Perm V)) ∈ premises s H M :=
  probe_mem_premises ((LocalAction.mem_probes_of_isGiant giant).2 ⟨subset, few⟩) mem

theorem kernel_mem_premises {a : LocalAction s M} (small : ¬IsGiant s a.group a.points) (mem : g ∈ H) :
    g • (a.kernel : Set (Perm V)) ∈ premises s H M :=
  probe_mem_premises ((LocalAction.mem_probes_of_small small).2 rfl) mem

/-- Each premise is a coset of a subgroup of quasi-polynomial index. -/
theorem exists_of_mem_premises (labels : AreLabels s H R M Λ) {E : Set (Perm V)} (mem : E ∈ premises s H M) :
    ∃ K ≤ H, K.relIndex H ≤ s.bound 13 ∧ E ∈ cosets H K := by
  obtain whole | probed := mem_union.1 mem
  · exact ⟨M, labels.le, labels.index.trans (s.bound_mono (by norm_num)), whole⟩
  · obtain ⟨⟨a, B, probe⟩, -, coset⟩ := mem_biUnion.1 probed
    exact ⟨_, fixing_le.trans (a.isLocal.le.trans labels.le), LocalAction.relIndex_probe_le labels probe, coset⟩

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {s : ∀ a, Scale (V a)} {H R M : ∀ a, Subgroup (Perm (V a))} {Λ : ∀ a, Finset (Perm (V a))}

@[ptime] theorem LocalAction.ptime_probes {i : ∀ a, LocalAction (s a) (M a)} (hs : PTime e s) (hi : PTime e i) :
    PTime e fun a => (i a).probes := by
  have few : PBound (ext e fun a => Fin ((s a).ω ^ 8 + 1)) fun p => (#(i p.1).points + 1) ^ p.2.1 :=
    Scale.pbound hs.weaken (2 + 8) fun ⟨a, k⟩ => by
      have points : #(i a).points < (s a).bound 2 :=
        (i a).card_points.trans_lt (Nat.pow_lt_pow_right one_lt_two (by nlinarith [(s a).large]))
      rw [← Scale.bound_pow]
      exact (Nat.pow_le_pow_left points _).trans (Nat.pow_le_pow_right (s a).bound_pos k.is_le)
  unfold probes
  polytime

theorem ptime_premises (hs : PTime e s) (hH : PTime e H) (hM : PTime e M)
    (labels : ∀ a, AreLabels (s a) (H a) (R a) (M a) (Λ a)) : PTime e fun a => premises (s a) (H a) (M a) := by
  have probes : Listed e fun a => Σ i : LocalAction (s a) (M a), i.probes :=
    (LocalAction.listed hs hM).sigma (.coeFinset (LocalAction.ptime_probes hs.weaken .var))
  refine (ptime_cosets hH hM (Scale.pbound hs 12 fun a => (labels a).index)).union <| .biUnion (.univ probes) <|
    ptime_cosets hH.weaken ?_ (Scale.pbound hs.weaken 13 fun p => LocalAction.relIndex_probe_le (labels p.1) p.2.2.2)
  exact .fixing_of_subset (Γ := fun p => p.2.1.points) .cosets (by polytime) (by polytime) (by polytime)
    (fun p => p.2.1.invariant) fun p => LocalAction.subset_of_mem_probes p.2.2.2

end AnyHardCode.Advice
