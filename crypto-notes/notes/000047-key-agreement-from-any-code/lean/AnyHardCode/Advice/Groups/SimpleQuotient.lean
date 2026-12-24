import AnyHardCode.Advice.Groups.Fixing
import AnyHardCode.Advice.Groups.PerfectGiants
import AnyHardCode.Advice.Groups.Primitive

/-! # A simple quotient of a perfect normal subgroup

A perfect normal subgroup `N` of `H` shows in a small action or in a giant, and so has a simple quotient `N / K` that is small
or alternating. We want an action of `H` in which `N` has exactly one orbit for each conjugate of `K`. Take a subgroup `D / K`
that is not normal, but that every automorphism of `N / K` sends to a conjugate: a Sylow subgroup in the small case, and the
stabilizer of a point in the alternating case. By Frattini's argument the cosets of the normalizer of `D` will do. They take
the place of the sets `Σᵢ` in the proof of Lemma 11.10. -/

namespace AnyHardCode.Advice
open Equiv Finset MulAction PermGroups
open Subgroup (normalizer)
open scoped Pointwise

variable {V : Type} [Fintype V] [DecidableEq V] {H N K D : Subgroup (Perm V)}

/-- The subgroups among which the solver searches: those above the kernel of a small action of a local subgroup. -/
def IsCandidate (s : Scale V) (H A : Subgroup (Perm V)) : Prop :=
  ∃ L B, IsLocal H L ∧ IsLocal H B ∧ (fixing L (cosets L B)).relIndex H ≤ s.bound 12 ∧ fixing L (cosets L B) ≤ A ∧ A ≤ H

/-- `N` acts as a simple group on its orbit of cosets of `A`, and its other orbits have other kernels. -/
structure ActsSimply (H N A : Subgroup (Perm V)) : Prop where
  moves : ¬N ≤ A
  simple : ∀ U ≤ N, N ≤ normalizer U → U ≤ fixing N (cosets N A) ∨ U ⊔ fixing N (cosets N A) = N
  frattini : H ⊓ normalizer (fixing N (cosets N A)) ≤ N ⊔ A

/-- **Frattini's argument.** -/
theorem actsSimply_normalizer (nested : K ≤ D) (inside : D ≤ N) (le : N ≤ H) (normal : N ≤ normalizer K)
    (simple : ∀ U ≤ N, N ≤ normalizer U → U ≤ K ∨ U ⊔ K = N) (moves : ¬N ≤ normalizer D)
    (conjugate : ∀ h ∈ H, h ∈ normalizer K → ∃ n ∈ N, n⁻¹ * h ∈ normalizer D) : ActsSimply H N (H ⊓ normalizer D) := by
  have above : K ≤ fixing N (cosets N (H ⊓ normalizer D)) :=
    le_fixing_cosets (nested.trans inside) (nested.trans (le_inf (inside.trans le) D.le_normalizer)) normal
  have kernel : fixing N (cosets N (H ⊓ normalizer D)) = K := by
    refine le_antisymm ((simple _ fixing_le (le_normalizer_fixing le_rfl invariant_cosets)).resolve_right fun all => ?_) above
    exact moves (all.ge.trans ((sup_le le_rfl above).trans (fixing_cosets_le.trans inf_le_right)))
  refine ⟨fun h => moves (h.trans inf_le_right), by rwa [kernel], fun h ⟨hH, hK⟩ => ?_⟩
  obtain ⟨n, hn, normalizes⟩ := conjugate h hH (kernel ▸ hK)
  exact mul_inv_cancel_left n h ▸ Subgroup.mul_mem_sup hn ⟨H.mul_mem (H.inv_mem (le hn)) hH, normalizes⟩

/-! ## A small quotient -/

/-- A nontrivial perfect group is no `p`-group, so one of its Sylow subgroups is neither trivial nor everything. -/
theorem exists_proper_sylow {G : Type} [Group G] [Finite G] [Group.IsPerfect G] {K : Subgroup G} [K.Normal] (proper : K ≠ ⊤) :
    ∃ P : Subgroup G, ¬P ≤ K ∧ P ⊔ K ≠ ⊤ ∧ ∀ φ : MulAut G, ∃ n : G, ∀ g ∈ P, n⁻¹ * φ g * n ∈ P := by
  obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.1 proper)
  have := Fact.mk prime
  let P : Sylow p G := default
  refine ⟨P, fun le => P.not_dvd_index (divides.trans (Subgroup.index_dvd_of_le le)), fun all => ?_, fun φ => ?_⟩
  · have onto : P.map (QuotientGroup.mk' K) = ⊤ := by
      rw [← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K), Subgroup.map_eq_map_iff]
      simpa using all
    have := QuotientGroup.nontrivial_iff.2 proper
    exact Group.IsPerfect.not_isNilpotent (G ⧸ K) ((onto ▸ P.isPGroup'.map _).of_equiv Subgroup.topEquiv).isNilpotent
  · obtain ⟨n, same⟩ := exists_smul_eq G P (φ • P)
    have same : MulAut.conj n • P.toSubgroup = φ • P.toSubgroup := congrArg Sylow.toSubgroup same
    exact ⟨n, fun g hg => Subgroup.mem_pointwise_smul_iff_inv_smul_mem.1 (same.ge (Subgroup.smul_mem_pointwise_smul g φ _ hg))⟩

/-- The small case. Here `W` is the kernel of an action in which `N` shows. -/
theorem exists_actsSimply_above {W : Subgroup (Perm V)} (le : N ≤ H) (normal : H ≤ normalizer N) (perfect : ⁅N, N⁆ = N)
    (inside : W ≤ H) (normalizes : N ≤ normalizer W) (moves : ¬N ≤ W) : ∃ A, W ≤ A ∧ A ≤ H ∧ ActsSimply H N A := by
  obtain ⟨K, above, ⟨proper, normalK⟩, maximal⟩ := Finite.exists_le_maximal (p := fun K => K < N ∧ N ≤ normalizer K)
    ⟨inf_lt_left.2 moves, (le_inf N.le_normalizer normalizes).trans Subgroup.inf_normalizer_le_normalizer_inf⟩
  have simple (U) (le : U ≤ N) (normalU : N ≤ normalizer U) : U ≤ K ∨ U ⊔ K = N :=
    (sup_le le proper.le).lt_or_eq.imp_left fun lt => le_sup_left.trans
      (maximal ⟨lt, (le_inf normalU normalK).trans (U.inf_normalizer_le_normalizer_sup K)⟩ le_sup_right)
  have := Subgroup.isPerfect_iff.2 perfect
  have := Subgroup.normal_subgroupOf_of_le_normalizer normalK
  obtain ⟨P, nontrivial, notAll, sylow⟩ := exists_proper_sylow (mt Subgroup.subgroupOf_eq_top.1 proper.not_ge)
  let D := P.map N.subtype ⊔ K
  have below : D ≤ N := sup_le (Subgroup.map_subtype_le P) proper.le
  refine ⟨H ⊓ normalizer D, le_inf inside ?contains, inf_le_left,
    actsSimply_normalizer le_sup_right below le normalK simple (fun normalD => ?moves) fun h hH hK => ?conjugate⟩
  case contains =>
    -- The kernel commutes with `N` modulo `K`.
    have central : ⁅W, N⁆ ≤ N ⊓ W := le_inf (Subgroup.le_normalizer_iff_commutator_le_right.1 (inside.trans normal))
      (Subgroup.le_normalizer_iff_commutator_le_left.1 normalizes)
    exact Subgroup.le_normalizer_iff_commutator_le_right.2
      ((Subgroup.commutator_mono le_rfl below).trans (central.trans (above.trans le_sup_right)))
  case moves =>
    obtain trivial | all := simple D below normalD
    · exact nontrivial (Subgroup.map_le_iff_le_comap.1 (le_sup_left.trans trivial))
    · exact notAll (Subgroup.map_injective N.subtype_injective <| by
        simpa [D, Subgroup.map_sup, proper.le, ← MonoidHom.range_eq_map] using all)
  case conjugate =>
    obtain ⟨n, conjugates⟩ := sylow (N.normalizerMonoidHom ⟨h, normal hH⟩)
    refine ⟨n, n.2, Subgroup.inf_normalizer_le_normalizer_sup _ _
      (Subgroup.mem_inf.2 ⟨Subgroup.mem_normalizer_fintype ?_, mul_mem (inv_mem (normalK n.2)) hK⟩)⟩
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, conjugates g hg, by simp [mul_assoc]⟩

/-! ## An alternating quotient -/

/-- The alternating case. -/
theorem IsGiant.exists_actsSimply {s : Scale V} {S : Finset (Set (Perm V))} (giant : IsGiant s N S) (le : N ≤ H)
    (normal : H ≤ normalizer N) (perfect : ⁅N, N⁆ = N) (p : S) :
    ∃ A, H ⊓ stabilizer (Perm V) p.1 ≤ A ∧ A ≤ H ∧ ActsSimply H N A ∧ IsGiant s N (cosets N A) := by
  classical
  let D := N ⊓ stabilizer (Perm V) p.1
  have above : H ⊓ stabilizer (Perm V) p.1 ≤ H ⊓ normalizer D :=
    le_inf inf_le_left ((inf_le_inf normal Subgroup.le_normalizer).trans Subgroup.inf_normalizer_le_normalizer_inf)
  have moves : ¬N ≤ normalizer D := fun normalD => by
    obtain ⟨q, other⟩ := Fintype.exists_ne_of_one_lt_card (by linarith [giant.seven_le]) p
    obtain ⟨n, hn, sends, -⟩ := giant.exists_sending p p q
    exact other (Subtype.ext (sends.symm.trans ((giant.mem_normalizer_iff p hn).1 (normalD hn))))
  have images (n) (hn : n ∈ N) : ∃ q : S, q.1 = n • p.1 := ⟨⟨_, giant.invariant n hn p p.2⟩, rfl⟩
  refine ⟨H ⊓ normalizer D, above, inf_le_left, ?_, ?_⟩
  · have nested : fixing N S ≤ D := le_inf fixing_le fun _ fixes => (mem_fixing.1 fixes).2 p.1 p.2
    exact actsSimply_normalizer nested inf_le_left le (le_normalizer_fixing le_rfl giant.invariant) (giant.simple perfect) moves
      fun h hH => giant.exists_conjugate perfect p (normal hH)
  · have stabilizes (n) (hn : n ∈ N) := (and_iff_right (le hn)).trans (giant.mem_normalizer_iff p hn)
    refine isGiant_cosets Subtype.val_injective images stabilizes giant.alternating (by simpa using giant.large) ?_
    grw [card_cosets, relIndex_le_card _ images ((inf_le_inf_right _ le).trans above), Fintype.card_coe, giant.small]

/-! ## Both cases -/

/-- A perfect normal subgroup acts on the cosets of some candidate as a simple group that is small or alternating. -/
theorem exists_actsSimply (maroti : Maroti) (s : Scale V) (le : N ≤ H) (normal : H ≤ normalizer N) (perfect : ⁅N, N⁆ = N)
    (nontrivial : N ≠ ⊥) : ∃ A, IsCandidate s H A ∧ ActsSimply H N A ∧
      ((fixing H (cosets N A)).relIndex H ≤ s.bound 12 ∨ IsLocal H A ∧ IsGiant s N (cosets N A)) := by
  obtain ⟨L, B, isLocal, nested, inside, contains, moves, small | giant⟩ := exists_small_or_giant maroti s le nontrivial
  all_goals replace moves : ¬N ≤ fixing L (cosets L B) := fun h => moves (h.trans fixing_cosets_le)
  · have normalizes := le_normalizer_fixing contains ((invariant_cosets (A := B)).mono contains)
    obtain ⟨A, above, below, acts⟩ := exists_actsSimply_above le normal perfect (fixing_le.trans inside) normalizes moves
    refine ⟨A, ⟨L, B, isLocal.mono nested inside, isLocal, small, above, below⟩, acts, .inl (le_trans ?_ small)⟩
    exact Subgroup.relIndex_le_of_le_left (le_fixing_cosets (fixing_le.trans inside) above normalizes)
      Subgroup.index_ne_zero_of_finite
  · obtain ⟨A, above, below, acts, giant⟩ :=
      (giant.of_normal contains (inside.trans normal) moves).exists_actsSimply le normal perfect ⟨B, self_mem_cosets⟩
    replace isLocal : IsLocal H A := isLocal.mono ((le_inf isLocal.le (stabilizer_subgroup B).ge).trans above) below
    have small := small_of_degree (s := s) isLocal le_rfl below (by linarith [A.relIndex_self, s.seven_le])
    exact ⟨A, ⟨A, A, isLocal, isLocal, small, fixing_le, below⟩, acts, .inr ⟨isLocal, giant⟩⟩

end AnyHardCode.Advice
