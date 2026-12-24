import AnyHardCode.Advice.Groups.Basic
import Shared.Complexity.PermGroups

/-! # Normal closures, commutators and solvability

These are the textbook algorithms. A normal closure is reached by adding conjugates of generators until nothing changes. The
commutator subgroup is the normal closure of the commutators of the generators. A group is solvable if taking commutator
subgroups leads to the trivial group. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped commutatorElement

section
variable {G : Type} [Group G] {H N : Subgroup G} {T : Set G}

/-- The group that the conjugates of `T` under `H` generate. -/
def conjugates (H : Subgroup G) (T : Set G) : Subgroup G := .closure {g | ∃ h ∈ H, ∃ t ∈ T, h * t * h⁻¹ = g}

theorem subset_conjugates : T ⊆ conjugates H T := fun t mem => Subgroup.subset_closure ⟨1, H.one_mem, t, mem, by simp⟩

theorem le_normalizer_conjugates : H ≤ Subgroup.normalizer (conjugates H T : Set G) := by
  refine Subgroup.le_normalizer_closure_iff.2 ?_
  rintro g hg _ ⟨h, hh, t, mem, rfl⟩
  exact Subgroup.subset_closure ⟨g * h, H.mul_mem hg hh, t, mem, by group⟩

theorem conjugates_le (subset : T ⊆ N) (normal : H ≤ Subgroup.normalizer (N : Set G)) : conjugates H T ≤ N :=
  (Subgroup.closure_le N).2 fun _ ⟨_, hh, t, mem, eq⟩ => eq ▸ (normal hh t).1 (subset mem)

/-- Normality can be checked on generators. -/
theorem le_normalizer_of_generators [Finite G] {S : Set G} (outer : Subgroup.closure S = H) (inner : Subgroup.closure T = N)
    (maps : ∀ h ∈ S, ∀ t ∈ T, h * t * h⁻¹ ∈ N) : H ≤ Subgroup.normalizer (N : Set G) :=
  outer.ge.trans <| (Subgroup.closure_le _).2 fun h mem => Subgroup.mem_normalizer_fintype <|
    inner.ge.trans <| (Subgroup.closure_le (N.comap (MulAut.conj h).toMonoidHom)).2 (maps h mem)

/-- So can commutativity modulo a normal subgroup. -/
theorem commutator_closure_le (normal : Subgroup.closure T ≤ Subgroup.normalizer (N : Set G))
    (commute : ∀ a ∈ T, ∀ b ∈ T, ⁅a, b⁆ ∈ N) : ⁅Subgroup.closure T, Subgroup.closure T⁆ ≤ N := by
  have extend {a b : G} (mem : a ∈ Subgroup.closure T) (commute : ∀ a ∈ T, ⁅a, b⁆ ∈ N) : ⁅b, a⁆ ∈ N := by
    rw [← commutatorElement_inv, inv_mem_iff]
    induction mem using Subgroup.closure_induction with
    | mem a mem => exact commute a mem
    | one => simp
    | mul a a' ha _ ih ih' => exact commutatorElement_mul_left_eq_conj_mul a a' b ▸ N.mul_mem ((normal ha _).1 ih') ih
    | inv a ha ih => simpa [commutatorElement_inv_left] using (normal (inv_mem ha) _).1 (N.inv_mem ih)
  exact Subgroup.commutator_le.2 fun a ha b hb => extend hb fun c hc => extend ha fun d hd => commute d hd c hc

theorem commutator_eq_conjugates (generates : Subgroup.closure T = H) : ⁅H, H⁆ = conjugates H (.image2 (⁅·, ·⁆) T T) := by
  subst generates
  refine le_antisymm (commutator_closure_le le_normalizer_conjugates (Set.image2_subset_iff.1 subset_conjugates)) ?_
  exact conjugates_le (Set.image2_subset_iff.2 fun a ha b hb =>
    Subgroup.commutator_mem_commutator (Subgroup.subset_closure ha) (Subgroup.subset_closure hb))
    (le_normalizer_commutator Subgroup.le_normalizer)

end

/-- A step that lowers a rank whenever it changes anything can be repeated until it changes nothing. -/
theorem _root_.Complexity.SmallIf.exists_fixedPoint {α : Type} {e : α → Tree} {S : α → Type} [∀ a, Coded (S a)]
    {P : ∀ a, S a → Prop} {start : ∀ a, S a} (small : SmallIf e P) (step : ∀ a, S a → S a) (rank : ∀ a, S a → ℕ)
    (hstart : PTime e start) (hstep : PTime (ext e S) fun p => step p.1 p.2) (low : PBound e fun a => rank a (start a))
    (holds : ∀ a, P a (start a)) (keeps : ∀ a s, P a s → P a (step a s))
    (lowers : ∀ a s, step a s ≠ s → rank a (step a s) < rank a s) :
    ∃ s : ∀ a, S a, PTime e s ∧ ∀ a, P a (s a) ∧ step a (s a) = s a := by
  classical
  simpa [erase_eq_empty_iff] using
    small.local_search start (fun a s => erase {step a s} s) rank hstart (by polytime) low holds (by grind)

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {H : ∀ a, Subgroup (Perm (V a))} {T : ∀ a, Set (Perm (V a))}

/-- Every computed group comes with generators. -/
private theorem exists_generators (hH : PTime e H) :
    ∃ S : ∀ a, Finset (Perm (V a)), PTime e S ∧ ∀ a, Subgroup.closure (S a : Set (Perm (V a))) = H a :=
  ⟨_, hH.coeSubgroup.generators, fun a => (closure_generators _).trans (H a).closure_eq⟩

@[ptime] theorem ptime_conjugates (hH : PTime e H) (hT : PTime e T) : PTime e fun a => conjugates (H a) (T a) := by
  have points := hT.points
  obtain ⟨S, _, outer⟩ := exists_generators hH
  obtain ⟨S', _, inner⟩ := exists_generators (e := ext e fun a => Subgroup (Perm (V a))) PTime.var
  let new (a N) : Set (Perm (V a)) := .image2 (fun h n => h * n * h⁻¹) (S a) (S' ⟨a, N⟩)
  have below (a N) (le : N ≤ conjugates (H a) (T a)) : .closure (new a N) ≤ conjugates (H a) (T a) :=
    (Subgroup.closure_le _).2 <| Set.image2_subset_iff.2 fun h hh n hn =>
      (le_normalizer_conjugates ((outer a).le (Subgroup.subset_closure hh)) n).1 <|
        le ((inner ⟨a, N⟩).le (Subgroup.subset_closure hn))
  obtain ⟨N, hN, stable⟩ := (SmallIf.of_bounded (.subgroups points)).exists_fixedPoint
    (P := fun a (N : Subgroup _) => T a ⊆ N ∧ N ≤ conjugates (H a) (T a)) (fun a N => N ⊔ .closure (new a N))
    (fun a N => Fintype.card (V a) ^ 2 - Nat.log 2 (Nat.card N)) hT.subgroupClosure
    (by simp only [new, ← coe_image₂, image₂, Function.uncurry_def]; polytime)
    (((PTime.fintypeCard points).pbound.pow 2).of_le fun _ => Nat.sub_le ..)
    (fun a => ⟨Subgroup.subset_closure, (Subgroup.closure_le _).2 subset_conjugates⟩)
    (fun a N ⟨above, le⟩ => ⟨fun _ mem => Subgroup.mem_sup_left (above mem), sup_le le (below a N le)⟩)
    fun a N grows => tsub_lt_tsub_left_of_le (log_card_le _) (log_card_lt (le_sup_left.lt_of_ne' grows))
  refine hN.congr fun a => (conjugates_le (stable a).1.1 ?_).antisymm (stable a).1.2
  exact le_normalizer_of_generators (outer a) (inner ⟨a, N a⟩) <|
    Set.image2_subset_iff.1 ((Subgroup.closure_le _).1 (sup_eq_left.1 (stable a).2))

@[ptime] theorem ptime_commutator (hH : PTime e H) : PTime e fun a => ⁅H a, H a⁆ := by
  have points := hH.coeSubgroup.points
  obtain ⟨S, _, generates⟩ := exists_generators hH
  refine (ptime_conjugates hH ?_).congr fun a => commutator_eq_conjugates (generates a)
  simp only [← coe_image₂, image₂, Function.uncurry_def, commutatorElement_def]
  polytime

@[ptime] theorem pdec_isSolvable (hH : PTime e H) : PDec e fun a => Group.IsSolvable (H a) := by
  have points := hH.coeSubgroup.points
  obtain ⟨N, hN, stable⟩ := (SmallIf.of_bounded (.subgroups points)).exists_fixedPoint
    (P := fun a N => N ≤ H a ∧ (Group.IsSolvable N → Group.IsSolvable (H a))) (fun _ N => ⁅N, N⁆)
    (fun _ N => Nat.log 2 (Nat.card N)) hH (ptime_commutator .var)
    (((PTime.fintypeCard points).pbound.pow 2).of_le fun a => log_card_le (H a)) (fun _ => ⟨le_rfl, id⟩)
    (fun _ N ⟨below, solves⟩ => ⟨N.commutator_le_self.trans below, solves ∘ isSolvable_of_commutator⟩)
    fun _ N shrinks => log_card_lt (N.commutator_le_self.lt_of_ne shrinks)
  refine (PDec.eq hN (.subgroupBot points)).congr fun a => ?_
  obtain ⟨⟨below, solves⟩, perfect⟩ := stable a
  refine ⟨fun _ => (N a).bot_or_nontrivial.resolve_right fun _ => ?_, fun trivial => solves (by rw [trivial]; infer_instance)⟩
  have := Subgroup.isPerfect_iff.2 perfect
  exact Group.IsPerfect.not_isSolvable (N a) (isSolvable_of_le below)

end AnyHardCode.Advice
