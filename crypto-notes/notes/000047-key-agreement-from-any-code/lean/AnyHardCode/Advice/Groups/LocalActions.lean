import AnyHardCode.Advice.Groups.Fixing
import AnyHardCode.Advice.Groups.Giants

/-! # The small actions and the giants of a group

Consider the actions of one local subgroup of `M` on the cosets of another, and keep those that are small or giants. They can be
listed in quasi-polynomial time, and `M` permutes them by conjugation. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

section
variable {V : Type} [Fintype V] [DecidableEq V] {s : Scale V} {M L : Subgroup (Perm V)} {S : Finset (Set (Perm V))} {m : Perm V}

/-- A giant is recognized by its 3-cycles. -/
theorem isGiant_iff (invariant : Invariant L S) : IsGiant s L S ↔ 2 * s.ω ^ 9 ≤ #S ∧ #S ≤ 2 ^ s.ω ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → (transporter (L : Set (Perm V)) S (Perm.threeCycle a b c)).Nonempty := by
  have induces (a b c : S) :
      Perm.threeCycle a b c ∈ induced L S ↔ (transporter (L : Set (Perm V)) S (Perm.threeCycle a.1 b.1 c.1)).Nonempty := by
    simp [mem_induced, Set.Nonempty, mem_transporter, Perm.threeCycle, Subtype.val_injective.map_swap, eq_comm]
  refine ⟨fun giant => ⟨giant.large, giant.small, fun a ha b hb c hc ab ac bc => ?_⟩, fun ⟨large, small, cycles⟩ =>
    ⟨invariant, large, small, Perm.alternatingGroup_le_of_threeCycle_mem fun a b c ab ac bc => ?_⟩⟩
  · exact (induces ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).1 <| giant.alternating
      (Perm.isThreeCycle_threeCycle (by simpa) (by simpa) (by simpa)).mem_alternatingGroup
  · exact (induces a b c).2 (cycles a a.2 b b.2 c c.2 (mod_cast ab) (mod_cast ac) (mod_cast bc))

theorem IsGiant.conj (giant : IsGiant s L S) (m : Perm V) : IsGiant s (MulAut.conj m • L) (m • S) := by
  have invariant : Invariant (MulAut.conj m • L) (m • S) := by
    rintro _ ⟨g, mem, rfl⟩ p hp
    simpa [mul_smul] using giant.invariant g mem _ (inv_smul_mem_iff.2 hp)
  obtain ⟨large, small, cycles⟩ := (isGiant_iff giant.invariant).1 giant
  rw [isGiant_iff invariant, card_smul_finset]
  simp only [smul_finset_def, forall_mem_image, ne_eq, smul_left_cancel_iff, Set.Nonempty, mem_transporter]
  refine ⟨large, small, fun a ha b hb c hc ab ac bc => ?_⟩
  obtain ⟨g, mem, acts⟩ := cycles a ha b hb c hc ab ac bc
  exact ⟨_, ⟨g, mem, rfl⟩, fun p hp => by simp [mul_smul, acts p hp, Perm.threeCycle, (MulAction.injective m).map_swap]⟩

omit [Fintype V] in
theorem IsLocal.conj (h : IsLocal M L) (mem : m ∈ M) : IsLocal M (MulAut.conj m • L) := by
  obtain ⟨p, q, above, below⟩ := h
  rw [← Subgroup.conj_smul_eq_self_of_mem mem]
  refine ⟨m • p, m • q, ?_, Subgroup.pointwise_smul_le_pointwise_smul_iff.2 below⟩
  rwa [← smul_finset_singleton, ← smul_finset_insert, fixing_conj, Subgroup.pointwise_smul_le_pointwise_smul_iff]

theorem IsLocal.card_orb_le {A : Subgroup (Perm V)} {C : Set (Perm V)} (isLocal : IsLocal M A) (s : Scale V) (le : L ≤ M)
    (coset : C ∈ cosets M A) : #(orb L C) ≤ s.bound 1 := by
  grw [(invariant_cosets.mono le).orb_subset coset, card_cosets, isLocal.relIndex_le s, s.bound_one]

/-- A local subgroup of `M` acts on the orbit of a coset of another. The kernel has small index, or the action is a giant. -/
structure LocalAction (s : Scale V) (M : Subgroup (Perm V)) where
  group : Subgroup (Perm V)
  points : Finset (Set (Perm V))
  isLocal : IsLocal M group
  orbit : ∃ A, IsLocal M A ∧ ∃ C ∈ cosets M A, orb group C = points
  small_or_giant : (fixing group points).relIndex M ≤ s.bound 12 ∨ IsGiant s group points

namespace LocalAction

theorem pair_injective : Function.Injective fun a : LocalAction s M => (a.group, a.points) := by
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  rfl

instance : Fintype (LocalAction s M) := have := Finite.of_injective _ (pair_injective (s := s) (M := M)); .ofFinite _

instance : DecidableEq (LocalAction s M) := Classical.decEq _

instance [Coded V] : Coded (LocalAction s M) := .comap _ pair_injective

theorem invariant (a : LocalAction s M) : Invariant a.group a.points :=
  let ⟨_, _, _, _, orbit⟩ := a.orbit
  orbit ▸ invariant_orb

theorem card_points (a : LocalAction s M) : #a.points ≤ s.bound 1 :=
  let ⟨_, isLocal, _, coset, orbit⟩ := a.orbit
  orbit ▸ isLocal.card_orb_le s a.isLocal.le coset

/-- The kernel of the action. -/
def kernel (a : LocalAction s M) : Subgroup (Perm V) := fixing a.group a.points

/-- The group `M` permutes its actions. -/
def conj (a : LocalAction s M) (mem : m ∈ M) : LocalAction s M where
  group := MulAut.conj m • a.group
  points := m • a.points
  isLocal := a.isLocal.conj mem
  orbit := by
    obtain ⟨A, isLocal, C, coset, orbit⟩ := a.orbit
    refine ⟨A, isLocal, m • C, invariant_cosets m mem C coset, Finset.ext fun _ => ?_⟩
    simp [← orbit, mem_orb, mem_smul_finset, Subgroup.mem_smul_pointwise_iff_exists, mul_smul]
  small_or_giant := a.small_or_giant.imp (fun small => by
    rwa [← Subgroup.relIndex_pointwise_smul (MulAut.conj m), Subgroup.conj_smul_eq_self_of_mem mem, ← fixing_conj] at small)
    (·.conj m)

end LocalAction

end

/-! ## Listing them -/

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {s : ∀ a, Scale (V a)} {M L : ∀ a, Subgroup (Perm (V a))} {S : ∀ a, Finset (Set (Perm (V a)))}

theorem pdec_isGiant (hs : PTime e s) (hL : PTime e L) (hS : PTime e S) (invariant : ∀ a, Invariant (L a) (S a)) :
    PDec e fun a => IsGiant (s a) (L a) (S a) := by
  have bound : PTime e fun a => 2 ^ (s a).ω := by simpa using Scale.ptime_bound hs 1
  have lifts : PTime (ext e fun a => Set (Perm (V a)) × Set (Perm (V a)) × Set (Perm (V a))) fun p =>
      transporter (L p.1 : Set (Perm (V p.1))) (S p.1) (Perm.threeCycle p.2.1 p.2.2.1 p.2.2.2) :=
    .transporter_of_bound .cosets (by polytime) (by polytime)
      (by simp only [Perm.threeCycle, Perm.mul_apply, swap_apply_def]; polytime) (fun _ => isCoset_coe _)
      hS.card.weaken.pbound fun p => invariant p.1
  simp only [isGiant_iff (invariant _)]
  polytime

theorem pdec_small_or_giant (hs : PTime e s) (hM : PTime e M) (hL : PTime e L) (hS : PTime e S)
    (invariant : ∀ a, Invariant (L a) (S a)) :
    PDec e fun a => (fixing (L a) (S a)).relIndex (M a) ≤ (s a).bound 12 ∨ IsGiant (s a) (L a) (S a) :=
  .or (.relIndex_le hM (.memSubgroup .var (hL.fixing_of_invariant .cosets hS invariant).weaken) (Scale.ptime_bound hs 12))
    (pdec_isGiant hs hL hS invariant)

namespace LocalAction
variable {i : ∀ a, LocalAction (s a) (M a)}

@[ptime] theorem ptime_group (hi : PTime e i) : PTime e fun a => (i a).group := PTree.fst hi

@[ptime] theorem ptime_points (hi : PTime e i) : PTime e fun a => (i a).points := PTree.snd hi

@[ptime] theorem ptime_kernel (hi : PTime e i) : PTime e fun a => (i a).kernel :=
  .fixing_of_invariant .cosets (ptime_group hi) (ptime_points hi) fun a => (i a).invariant

@[ptime] theorem pdec_giant (hs : PTime e s) (hi : PTime e i) : PDec e fun a => IsGiant (s a) (i a).group (i a).points :=
  pdec_isGiant hs (ptime_group hi) (ptime_points hi) fun a => (i a).invariant

/-- We can list each local subgroup with each of its orbits on the cosets of another. -/
theorem exists_orbits (hs : PTime e s) (hM : PTime e M) :
    ∃ orbits : ∀ a, Finset (Subgroup (Perm (V a)) × Finset (Set (Perm (V a)))), PTime e orbits ∧
      ∀ a p, p ∈ orbits a ↔ IsLocal (M a) p.1 ∧ ∃ A, IsLocal (M a) A ∧ ∃ C ∈ cosets (M a) A, orb p.1 C = p.2 := by
  classical
  have groups : Listed e fun a => locals (M a) := .coeFinset (ptime_locals hs hM)
  have starts : Listed (ext e fun a => locals (M a)) fun p => cosets (M p.1) p.2.1 :=
    .coeFinset <| ptime_cosets hM.weaken (by polytime) <|
      Scale.pbound hs.weaken 1 fun p => by simpa using (mem_locals.1 p.2.2).relIndex_le (s p.1)
  have points : PTime (ext e fun a => locals (M a) × Σ A : locals (M a), cosets (M a) A.1) fun p => orb p.2.1.1 p.2.2.2.1 :=
    .orb_of_bound .cosets (by polytime) (by polytime) <| Scale.pbound hs.weaken 1 fun ⟨a, L, A, C⟩ =>
      (mem_locals.1 A.2).card_orb_le (s a) (mem_locals.1 L.2).le C.2
  exact ⟨fun a => univ.image fun i : locals (M a) × Σ A : locals (M a), cosets (M a) A.1 => (i.1.1, orb i.1.1 i.2.2.1),
    by polytime, fun a (L, S) => by simp [← exists_and_left, and_left_comm]⟩

/-- Testing these lists the actions. -/
@[ptime] theorem listed (hs : PTime e s) (hM : PTime e M) : Listed e fun a => LocalAction (s a) (M a) := by
  obtain ⟨orbits, time, mem⟩ := exists_orbits hs hM
  have passing : Listed e fun a =>
      {i : orbits a // (fixing i.1.1 i.1.2).relIndex (M a) ≤ (s a).bound 12 ∨ IsGiant (s a) i.1.1 i.1.2} :=
    .subtype (.coeFinset time) <| pdec_small_or_giant hs.weaken hM.weaken (by polytime) (by polytime) fun p =>
      let ⟨_, _, _, _, _, orbit⟩ := (mem _ _).1 p.2.2
      orbit ▸ invariant_orb
  refine passing.of_surjective (f := fun a i => ⟨i.1.1.1, i.1.1.2, ((mem a _).1 i.1.2).1, ((mem a _).1 i.1.2).2, i.2⟩) ?_
    fun a i => ⟨⟨⟨(i.group, i.points), (mem a _).2 ⟨i.isLocal, i.orbit⟩⟩, i.small_or_giant⟩, rfl⟩
  exact PTree.self.snd

end LocalAction

end AnyHardCode.Advice
