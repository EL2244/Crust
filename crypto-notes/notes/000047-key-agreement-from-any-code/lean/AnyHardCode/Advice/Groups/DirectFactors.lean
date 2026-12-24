import AnyHardCode.Advice.Groups.Basic
import AnyHardCode.Advice.Groups.SimpleQuotient
import AnyHardCode.Advice.Groups.Supplement

/-! # Simple groups on different orbits are independent

Let a perfect normal subgroup `N` of `H` act as a simple group on each of its orbits among the cosets of `A`, with a different
kernel on each. Then it acts as the direct product of these groups. Indeed, if two normal subgroups both move one orbit, then so
do their commutators. Hence a least normal subgroup that moves this orbit lies in the kernel on every other. This is the paper's
fact (Simple quotients). -/

namespace AnyHardCode.Advice
open Classical Equiv Finset PermGroups
open Subgroup (normalizer)
open scoped Pointwise

variable {V : Type} [Fintype V] [DecidableEq V] {H N A U W : Subgroup (Perm V)} {n : Perm V} {p : Set (Perm V)}

theorem cosets_eq_orb : cosets N A = orb N (A : Set (Perm V)) := Finset.ext fun _ => mem_cosets.trans mem_orb.symm

theorem cosets_mono (le : N ≤ H) : cosets N A ⊆ cosets H A := by simpa only [cosets_eq_orb] using orb_mono le

/-- The perfect normal subgroup `N` acts as a simple group on each orbit, with a different kernel on each. -/
structure ActsSemisimply (H N A : Subgroup (Perm V)) : Prop extends ActsSimply H N A where
  subgroup : A ≤ H
  le : N ≤ H
  normal : H ≤ normalizer N
  perfect : ⁅N, N⁆ = N

namespace ActsSemisimply

/-- The kernel on any other orbit moves the orbit of `A`. -/
theorem kernel_moves (acts : ActsSemisimply H N A) (other : p ∈ cosets H A \ cosets N A) :
    ¬fixing N (orb N p) ≤ fixing N (cosets N A) := by
  obtain ⟨mem, outside⟩ := mem_sdiff.1 other
  obtain ⟨h, hh, rfl⟩ := mem_cosets.1 mem
  contrapose outside with inside
  have normalizes : h ∈ normalizer (fixing N (cosets N A)) := Subgroup.mem_normalizer_fintype fun k fixes =>
    inside (conj_mem_fixing_orb (acts.normal hh) (cosets_eq_orb (V := V) ▸ fixes))
  obtain ⟨n, hn, a, ha, rfl⟩ :=
    (Subgroup.coe_mul_of_right_le_normalizer_left N A (acts.subgroup.trans acts.normal)).le (acts.frattini ⟨hh, normalizes⟩)
  rw [mul_smul, smul_coe_set ha]
  exact smul_mem_cosets hn

/-- If two normal subgroups of `N` move the orbit of `A`, then so does their intersection. -/
theorem inf_moves (acts : ActsSemisimply H N A) (hU : U ≤ N) (hW : W ≤ N) (normalU : N ≤ normalizer U)
    (normalW : N ≤ normalizer W) (movesU : ¬U ≤ fixing N (cosets N A)) (movesW : ¬W ≤ fixing N (cosets N A)) :
    ¬U ⊓ W ≤ fixing N (cosets N A) := by
  intro inside
  have commute : ⁅U, W⁆ ≤ fixing N (cosets N A) := inside.trans' <|
    le_inf (Subgroup.le_normalizer_iff_commutator_le_left.1 (hW.trans normalU))
      (Subgroup.le_normalizer_iff_commutator_le_right.1 (hU.trans normalW))
  -- Up to the kernel, each of the two groups is all of `N`. So `N` would act as an abelian group.
  have kernel := le_normalizer_fixing le_rfl (invariant_cosets (G := N) (A := A))
  have abelian := commutator_sup_le (hU.trans kernel) (hW.trans kernel)
  rw [sup_comm _ U, sup_comm _ W, (acts.simple U hU normalU).resolve_left movesU,
    (acts.simple W hW normalW).resolve_left movesW, acts.perfect, sup_of_le_left commute] at abelian
  exact movesU (hU.trans abelian)

/-- **A direct factor.** A normal subgroup that moves the orbit of `A` can do there all that `N` does, and nothing elsewhere. -/
theorem exists_only_there (acts : ActsSemisimply H N A) (hU : U ≤ N) (normalU : N ≤ normalizer U) (moves : ¬U ≤ A)
    (hn : n ∈ N) : ∃ u ∈ fixing U (cosets H A \ cosets N A), ∀ p ∈ cosets N A, u • p = n • p := by
  obtain ⟨W, ⟨hW, normalW, movesW⟩, least⟩ := exists_minimal_of_wellFoundedLT
    (fun W => W ≤ U ∧ N ≤ normalizer W ∧ ¬W ≤ fixing N (cosets N A))
    ⟨U, le_rfl, normalU, fun inside => moves (inside.trans fixing_cosets_le)⟩
  have elsewhere (p) (other : p ∈ cosets H A \ cosets N A) : W ≤ W ⊓ fixing N (orb N p) := by
    have kernel := le_normalizer_fixing le_rfl (invariant_orb (G := N) (p := p))
    refine least ⟨inf_le_left.trans hW, (le_inf normalW kernel).trans Subgroup.inf_normalizer_le_normalizer_inf, ?_⟩ inf_le_left
    exact acts.inf_moves (hW.trans hU) fixing_le normalW kernel movesW (acts.kernel_moves other)
  have full := (acts.simple W (hW.trans hU) normalW).resolve_left movesW
  obtain ⟨w, hw, k, hk, rfl⟩ := (Subgroup.coe_mul_of_right_le_normalizer_left W _ (fixing_le.trans normalW)).le (full.ge hn)
  exact ⟨w, mem_fixing.2 ⟨hW hw, fun p other => (mem_fixing.1 (elsewhere p other hw).2).2 p mem_orb_self⟩,
    fun p mem => by rw [mul_smul, (mem_fixing.1 hk).2 p mem]⟩

/-- By conjugation, a normal subgroup of `H` inside `N` that moves any coset moves all the orbits separately. -/
theorem movesSeparately (acts : ActsSemisimply H N A) (hU : U ≤ N) (normalU : H ≤ normalizer U)
    (moves : ¬U ≤ fixing N (cosets H A)) : MovesSeparately U N (cosets H A) := by
  intro p mem q same
  obtain ⟨h, hh, rfl⟩ := mem_cosets.1 mem
  have orbits {q} : h • q ∈ orb N (h • (A : Set (Perm V))) ↔ q ∈ cosets N A := by
    rw [smul_mem_orb_smul (acts.normal hh), cosets_eq_orb]
  obtain ⟨q, rfl⟩ := MulAction.surjective h q
  obtain ⟨n, hn, rfl⟩ := mem_cosets.1 (orbits.1 same)
  obtain ⟨u, fixes, agrees⟩ :=
    acts.exists_only_there hU (acts.le.trans normalU) (fun below => moves (le_fixing_cosets hU below normalU)) hn
  refine ⟨h * u * h⁻¹, mem_fixing.2 ⟨(normalU hh u).1 (fixing_le fixes), (MulAction.surjective h).forall.2 fun r other => ?_⟩,
    by simp only [mul_smul, inv_smul_smul, agrees _ self_mem_cosets]⟩
  rw [mem_sdiff, orbits, invariant_cosets.smul_mem_iff hh] at other
  simp only [mul_smul, inv_smul_smul, (mem_fixing.1 fixes).2 r (mem_sdiff.2 other)]

end ActsSemisimply

end AnyHardCode.Advice
