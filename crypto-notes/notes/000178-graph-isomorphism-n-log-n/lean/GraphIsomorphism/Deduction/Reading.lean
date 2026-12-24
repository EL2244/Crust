import GraphIsomorphism.Deduction.Calls

/-!
# Carrying out a trial

Orbits are read one at a time, smallest first, until one is an obstruction. They are disjoint, so the whole trial costs
no more than one update on all of the set.
-/

noncomputable section

namespace GraphIsomorphism.GiantCase

open Complexity Equiv Finset PermGroups Pointwise Deduction

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω X L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)]
  [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {parts : ∀ a, Finset (Finset (X a))} {D unit : α → ℕ}
  {P P' : ∀ a, Pattern (V a) (Ω a) (X a)} {U : ∀ a, Finset (Ω a)} {N : ∀ a, Finset (X a)}

/-- There is room to store a pattern with `O(log n)` pins. -/
theorem small (h : GiantCase O e I parts D unit) :
    SmallIf e fun a P => Admissible (I a) (parts a) P ∧ #P.pins ≤ 18 * lg (Fintype.card (Ω a)) := by
  obtain ⟨hV, hΩ, -, -⟩ := h.effective
  have hΓ := ptime_ground h.ptime_parts
  have lists := SmallIf.finset_card_le (h.time.pow 18) (Bounded.permutations hV)
  obtain ⟨b, hb, le⟩ := (SmallIf.list hΓ.card.pbound (.mem hΓ.sorted)).prod
    ((SmallIf.of_bounded (P := fun _ _ => True) (.finset hΩ)).prod
      ((SmallIf.of_bounded (P := fun _ _ => True) (.subgroups hV)).prod (lists.prod lists)))
  refine ⟨b, hb, fun a P ⟨adm, few⟩ => ?_⟩
  have short := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (h.eight_le a)) few).trans_eq (pow_mul' ..)
  exact le a (sorted P.pins, P.window, P.group, P.inX, P.inY)
    ⟨⟨by simpa using card_le_card adm.pins_subset, fun z hz => mem_sorted.2 (adm.pins_subset (mem_sorted.1 hz))⟩,
      trivial, trivial, adm.listX.card_le.trans short, adm.listY.card_le.trans short⟩

/-- One step of a trial: a smallest unread orbit `S`, if there is one, is read or found to be an obstruction. -/
theorem read_one (h : GiantCase O e I parts D unit) (hP : PTime e P') (hU : PTime e U) (sub : ∀ a, U a ⊆ (I a).window)
    (trial : ∀ a, Trial (I a) (parts a) (P a) (U a) (N a) (P' a)) :
    ∃ S : ∀ a, Finset (Ω a), (∀ a, S a ⊆ U a \ (P' a).window) ∧
      Finds O e (fun a => #(ground (parts a)) ^ (#(P a).pins + #(N a) + 4) * (unit a * weight (D a) (P a).group (S a)))
        fun a => Sum.elim
          (fun Q => Trial (I a) (parts a) (P a) (U a) (N a) Q ∧ (S a).Nonempty ∧ Q.window = (P' a).window ∪ S a)
          (Tried (I a) (parts a) (P a) (U a) (N a)) := by
  obtain ⟨hV, hΩ, act, -⟩ := h.effective
  -- Find a point of such an orbit,
  obtain ⟨next, hnext, smallest⟩ := PDec.exists_ptime (p := fun a (next : Option (Ω a)) =>
    (next = none → U a ⊆ (P' a).window) ∧ ∀ p, next = some p → p ∈ U a \ (P' a).window ∧
      ∀ q ∈ U a \ (P' a).window, #(orb (P' a).group p) ≤ #(orb (P' a).group q)) hΩ.option (by polytime) fun a => by
    obtain empty | nonempty := (U a \ (P' a).window).eq_empty_or_nonempty
    · exact ⟨none, fun _ => sdiff_eq_empty_iff_subset.1 empty, nofun⟩
    · obtain ⟨p, least⟩ := exists_min_image _ (fun p => #(orb (P' a).group p)) nonempty
      exact ⟨some p, nofun, fun _ eq => Option.some.inj eq ▸ least⟩
  have subset (a) : (next a).elim ∅ (fun p => orb (P' a).group p) ⊆ U a \ (P' a).window := by
    cases eq : next a
    exacts [empty_subset _, (trial a).orb_subset ((smallest a).2 _ eq).1]
  -- and apply Lemma 7.7 to the orbit.
  have update := h.update (U := fun a => (next a).elim ∅ fun p => orb (P' a).group p) hP (by polytime)
    (fun a => (trial a).new) (fun a => by cases next a; exacts [invariant_empty, invariant_orb])
    fun a => (subset a).trans (sdiff_subset.trans (sub a))
  refine ⟨_, subset, (update.finish (fun a result => if next a = none then .inr (P' a, next a) else
    result.elim (.inr (P' a, next a)) fun Q => .inl Q) (by polytime) fun a result spec => ?_).mono fun a => ?_⟩
  · have unread := subset a
    obtain ⟨all, least⟩ := smallest a
    generalize next a = choice at *
    obtain _ | p := choice
    · exact ⟨trial a, all rfl⟩
    rw [ite_eq_right (by simp)]
    obtain _ | Q := result
    · exact ⟨trial a, (least p rfl).1, spec, (least p rfl).2⟩
    obtain ⟨adm, pins, window⟩ := spec
    exact ⟨⟨(trial a).old, (trial a).invariant, (trial a).unpinned, adm, pins.trans (trial a).pins_eq,
      window ▸ (trial a).subset.trans subset_union_left,
      window ▸ union_subset (trial a).subset_union (unread.trans (sdiff_subset.trans subset_union_right))⟩,
      ⟨p, mem_orb_self⟩, window⟩
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (h.eight_le a))
      (Nat.add_le_add_right (trial a).card_pins_le 4))
      (Nat.mul_le_mul_left _ (weight_mono (h.base_pos a) (trial a).group_le Subset.rfl))

/-- The points of `N` are pinned, and `U` is read as far as possible. Each point of `U` is paid for once. -/
theorem trial (h : GiantCase O e I parts D unit) (hP : PTime e P) (hU : PTime e U) (hN : PTime e N)
    (adm : ∀ a, Admissible (I a) (parts a) (P a)) (inv : ∀ a, Invariant (P a).group (U a))
    (sub : ∀ a, U a ⊆ (I a).window) (unpinned : ∀ a, N a ⊆ ground (parts a) \ (P a).pins) (six : ∀ a, #(N a) ≤ 6)
    (few : ∀ a, #(P a).pins + 6 ≤ 18 * lg (Fintype.card (Ω a))) :
    Finds O e (fun a => #(ground (parts a)) ^ (#(P a).pins + 10) * (unit a * weight (D a) (P a).group (U a)))
      fun a => Tried (I a) (parts a) (P a) (U a) (N a) := by
  have hV := h.effective.points
  -- Pin the points of `N`.
  have hB : PTime e fun a => (P a).group := by polytime
  have hΓ := ptime_ground h.ptime_parts
  have onΓ (a) := invariant_ground (adm a).invariant_parts
  have inΓ (a) : N a ⊆ ground (parts a) := (unpinned a).trans sdiff_subset
  have stabilizer := PTime.fixing_of_subset h.action hB hN hΓ onΓ inΓ
  obtain ⟨reps, hreps, images⟩ := exists_lists h.action hB hΓ hN onΓ inΓ six
  have pinned : PTime e fun a => (P a).pin (N a) (reps a) := by
    simp only [Pattern.pin, Finset.mul_def]
    polytime
  let Inv (a) := Trial (I a) (parts a) (P a) (U a) (N a)
  have start (a) : Inv a ((P a).pin (N a) (reps a)) :=
    ⟨adm a, inv a, unpinned a, (adm a).pin (unpinned a) (images a), rfl, Subset.rfl, subset_union_left⟩
  obtain ⟨S, subset, step⟩ := (h.given Inv).read_one (P := fun p : With Inv => P p.1.1) (P' := fun p => p.1.2)
    (U := fun p => U p.1.1) (N := fun p => N p.1.1) (by polytime) (by polytime) (fun _ => sub _) fun p => p.2
  -- Read on. The credit of a state is the price of what is still unread.
  let price (a) (S : Finset (Ω a)) :=
    #(ground (parts a)) ^ (#(P a).pins + #(N a) + 4) * (unit a * weight (D a) (P a).group S)
  have mono (a) {S S'} (sub : S ⊆ S') : price a S ≤ price a S' :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (weight_mono (h.base_pos a) le_rfl sub))
  refine (Finds.loop Inv (rank := fun a Q => #(U a \ Q.window)) (credit := fun a Q => price a (U a \ Q.window))
    (fun a => (P a).pin (N a) (reps a)) (cost := fun p => price p.1.1 (S p))
    (h.small.mono fun a Q trial => ⟨trial.new, ?_⟩).bounded_subtype pinned start
    (hU.card.pbound.of_le fun _ => card_le_card sdiff_subset) (fun p => mono _ (subset p)) (step.imp ?_)).mono
    fun a => ?_
  · exact trial.card_pins_le.trans ((Nat.add_le_add_left (six a) _).trans (few a))
  · rintro p (Q | r) spec
    · obtain ⟨trial, nonempty, window⟩ := spec
      have rest : U p.1.1 \ Q.window = (U p.1.1 \ p.1.2.window) \ S p := by ext; simp [window, and_assoc]
      refine ⟨trial, ?_, ?_⟩ <;> simp only [rest, price]
      · exact card_lt_card (sdiff_ssubset (subset p) nonempty)
      · rw [← weight_sdiff (subset p)]
        exact le_of_eq (by ring)
    · exact spec
  · exact (mono a sdiff_subset).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (h.eight_le a)) (by have := six a; omega)))

end GraphIsomorphism.GiantCase
