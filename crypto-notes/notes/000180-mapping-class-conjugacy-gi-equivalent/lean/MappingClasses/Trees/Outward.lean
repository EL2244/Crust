import MappingClasses.Trees.Refinement

/-!
# From the core outward (Step 2 of Proposition 7.8)

A *partner* of an end of the first class is an end of the second class with the same colour. Suppose that a stable
colouring leaves just one partner for each end at a branch point of the first core, and for one further end of that
core. Then it does so along the whole core, and we show that the two classes match.

We choose a bijection on one piece in each orbit and carry it around. These choices agree across the curves of the core,
and we make them agree across the curves of the trees by choosing again, one level at a time.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

namespace Diagram

variable {Δ : Diagram} {E : Finset (Fin Δ.size × Fin Δ.size)} {R : Fin Δ.size → Fin Δ.size → Prop} {a x y : Fin Δ.size}
  {η ω : Fin Δ.size → Fin Δ.size}

/-- `y` is an end of the second class with the colour of `x`. -/
def Partner (Δ : Diagram) (E : Finset (Fin Δ.size × Fin Δ.size)) (x y : Fin Δ.size) : Prop :=
  (x, y) ∈ E ∧ Δ.first y = false

/-- The end `x` has at most one partner. -/
def Forced (Δ : Diagram) (E : Finset (Fin Δ.size × Fin Δ.size)) (x : Fin Δ.size) : Prop :=
  ∀ y z, Δ.Partner E x y → Δ.Partner E x z → y = z

/-- At the end `x`, the map `η` makes a choice that `R` allows, and satisfies conditions (i) and (iii) of Lemma 7.7. -/
structure Chooses (Δ : Diagram) (R : Fin Δ.size → Fin Δ.size → Prop) (η : Fin Δ.size → Fin Δ.size) (x : Fin Δ.size) :
    Prop where
  allowed : R x (η x)
  act : η (Δ.act x) = Δ.act (η x)
  iso : Δ.Iso x η

namespace Valid

variable (h : Δ.Valid)
include h

/-! ## Choosing on one piece in each orbit -/

theorem period_dvd {n : ℕ} (returns : Δ.piece ((Δ.act ^ n) x) = Δ.piece x) : Δ.period x ∣ n := by
  rw [← Nat.mod_add_div n (Δ.period x), pow_add, Perm.mul_apply, ← h.iterate_ret rfl,
    (h.piece_pow _).2 (h.piece_iterate_ret ..)] at returns
  refine Nat.dvd_of_mod_eq_zero (by_contra fun ne => ?_)
  exact (Nat.mod_lt n (h.isLeast_period x).1.1).not_ge ((h.isLeast_period x).2 ⟨Nat.pos_of_ne_zero ne, returns⟩)

/-- If each piece of the first class has an allowed bijection, then these can be chosen to commute with the classes. -/
theorem exists_chooses (invariant : ∀ x y, R x y → R (Δ.act x) (Δ.act y))
    (period : ∀ x y, R x y → Δ.period y = Δ.period x)
    (each : ∀ x, Δ.first x → ∃ ω, Δ.Iso x ω ∧ ∀ z ∈ Δ.ends x, R z (ω z)) : ∃ η, ∀ x, Δ.first x → Δ.Chooses R η x := by
  classical
  suffices ∀ l : List (Fin Δ.size), ∃ η, ∀ x ∈ l, Δ.first x → Δ.Chooses R η x by simpa using this (List.finRange _)
  intro l
  induction l with
  | nil => simp [Nonempty.intro (@id (Fin Δ.size))]
  | cons x l ih =>
    obtain ⟨η, old⟩ := ih
    by_cases first : Δ.first x = true
    swap
    · exact ⟨η, List.forall_mem_cons.2 ⟨(absurd · first), old⟩⟩
    obtain ⟨ω, iso, allowed⟩ := each x first
    obtain ⟨θ, carried, commutes⟩ := Blocks.exists_carried Δ.act (Δ.ends x) ω fun n z hz returns => by
      obtain ⟨t, rfl⟩ := h.period_dvd (returns.trans hz.symm)
      rw [← h.iterate_ret rfl, h.map_iterate_ret iso hz, h.iterate_ret rfl, period _ _ (allowed z hz)]
    let O := Blocks.orbits Δ.act (Δ.ends x)
    have new (y) (mem : y ∈ O) : Δ.Chooses R θ y := by
      refine ⟨?_, commutes y mem, ?_⟩ <;> obtain ⟨n, z, hz, rfl⟩ := mem
      · rw [carried n z hz]
        induction n with
        | zero => exact allowed z hz
        | succ n ih => rw [pow_succ']; exact invariant _ _ ih
      · exact h.iso_of_piece_eq ((h.piece_pow n).2 hz) (h.iso_carried iso n (carried n))
    have whole {y w} (same : w ∈ Δ.ends y) : y ∈ O → w ∈ O := fun ⟨n, z, hz, eq⟩ =>
      ⟨n, (h.iso_pow x n).bijOn.surjOn (same.trans (eq ▸ (h.piece_pow n).2 hz))⟩
    refine ⟨fun y => (if y ∈ O then θ else η) y, fun y mem first => ?_⟩
    have good : Δ.Chooses R (if y ∈ O then θ else η) y := by
      split
      exacts [new y ‹_›, old y ((List.mem_cons.1 mem).resolve_left fun eq => ‹y ∉ O› ⟨0, x, rfl, eq.symm⟩) first]
    exact ⟨good.allowed, by simpa only [O, Blocks.apply_mem_orbits] using good.act,
      h.iso_congr good.iso fun w hw => by simp only [Iff.intro (whole hw) (whole hw.symm)]⟩

/-! ## The core -/

variable (hE : Δ.IsStable E)
include hE

theorem partner_opp (partner : Δ.Partner E x y) : Δ.Partner E (Δ.opp x) (Δ.opp y) :=
  ⟨hE.opp partner.1, (h.first_opp y).trans partner.2⟩

theorem partner_act (partner : Δ.Partner E x y) : Δ.Partner E (Δ.act x) (Δ.act y) :=
  ⟨hE.blocks.apply partner.1, (h.first_act y).trans partner.2⟩

theorem partner_extend (partner : Δ.Partner E x y) :
    ∃ ω, Δ.Iso x ω ∧ ω x = y ∧ ∀ z ∈ Δ.ends x, Δ.Partner E z (ω z) := by
  obtain ⟨ω, iso, rfl, keeps⟩ := hE.extend partner.1
  exact ⟨ω, iso, rfl, fun z hz => ⟨keeps z hz, (h.first_eq (iso.bijOn.mapsTo hz)).trans partner.2⟩⟩

/-- Between its branch points the core consists of paths, along which each partner forces the next. -/
theorem forced_of_isCore (branches : ∀ x ∈ Δ.branches true, Δ.Forced E x) (ha : Δ.IsCore a) (first : Δ.first a)
    (forced : Δ.Forced E a) (hx : Δ.IsCore x) (first' : Δ.first x) : Δ.Forced E x := by
  refine h.core_induction (P := fun x => Δ.first x → Δ.Forced E x) (fun x forced first y z hy hz => ?_)
    (fun x y hx hy same forced first => ?_) ha hx (first.trans first'.symm) (fun _ => forced) first'
  · exact Function.Involutive.injective h.opp_opp <| forced ((h.first_opp x).symm.trans first) _ _
      (h.opp_opp x ▸ h.partner_opp hE hy) (h.opp_opp x ▸ h.partner_opp hE hz)
  replace forced := forced ((h.first_eq same).symm.trans first)
  obtain rfl | other := eq_or_ne y x
  · exact forced
  intro u v hu hv
  obtain ⟨ω, iso, rfl, keeps⟩ := h.partner_extend hE hu
  obtain ⟨ω', iso', rfl, keeps'⟩ := h.partner_extend hE hv
  have agree : ω' x = ω x := forced _ _ (keeps' x same.symm) (keeps x same.symm)
  obtain ⟨z, hz, eq⟩ := iso.bijOn.surjOn (a := ω' y)
    ((iso'.bijOn.mapsTo same.symm).symm.trans (agree ▸ iso.bijOn.mapsTo same.symm))
  obtain rfl | third := eq_or_ne z y
  · exact eq
  -- Otherwise `x`, `y` and `z` are three endless ends of one piece.
  obtain ⟨ex, ey⟩ := h.endless_of_isCore hx hy same other
  have ez := (hE.alike (keeps z hz).1).endless.1 (eq ▸ (hE.alike hv.1).endless.2 ey)
  have ne : z ≠ x := fun k => other (iso'.bijOn.injOn rfl same.symm (by rw [agree, ← eq, k]))
  refine branches y (mem_filter.2 ⟨ey, first, le_trans ?_ (card_le_card (s := {z, y, x}) ?_)⟩) _ _ hu hv
  · simp [third, ne, other]
  · simp [insert_subset_iff, ex, ey, ez, same, mem_ends.1 hz]

/-! ## The trees -/

/-- Choices that agree across the curves of the trees down to some level can be made to agree one level further out. -/
theorem exists_agree_succ {k : ℕ} (chooses : ∀ x, Δ.first x → Δ.Chooses (Δ.Partner E) η x)
    (agree : ∀ x, Δ.first x → Δ.Inward x → Δ.opp x ∈ Δ.long (k + 1) → η x = Δ.opp (η (Δ.opp x))) :
    ∃ η, (∀ x, Δ.first x → Δ.Chooses (Δ.Partner E) η x) ∧
      ∀ x, Δ.first x → Δ.Inward x → Δ.opp x ∈ Δ.long k → η x = Δ.opp (η (Δ.opp x)) := by
  -- A piece that agrees with its parent keeps its bijection. The others follow their parents.
  let Settled (x) := ∀ z ∈ Δ.ends x, Δ.Inward z → η z = Δ.opp (η (Δ.opp z))
  have commutes (x) (first : Δ.first x) : Δ.opp (η (Δ.opp (Δ.act x))) = Δ.act (Δ.opp (η (Δ.opp x))) := by
    rw [h.opp_act, (chooses _ ((h.first_opp x).trans first)).act, h.opp_act]
  obtain ⟨η', new⟩ := h.exists_chooses
    (R := fun x y => Δ.first x ∧ Δ.Partner E x y ∧ (Δ.Inward x → y = Δ.opp (η (Δ.opp x))) ∧ (Settled x → y = η x))
    (fun x y ⟨first, partner, follows, keeps⟩ => by
      refine ⟨(h.first_act x).trans first, h.partner_act hE partner, fun inward => ?_, fun settled => ?_⟩
      · rw [commutes x first, follows (h.isSymmetry_act.inward.1 inward)]
      rw [(chooses x first).act, keeps fun z hz inward => Δ.act.injective ?_]
      have first := (h.first_eq hz).trans first
      rw [← commutes z first, ← (chooses z first).act]
      exact settled _ ((h.piece_act ..).2 hz) (h.isSymmetry_act.inward.2 inward))
    (fun x y allowed => (hE.alike allowed.2.1.1).period)
    fun x first => by
      by_cases settled : Settled x
      · exact ⟨η, (chooses x first).iso, fun z hz =>
          have first := (h.first_eq hz).trans first
          ⟨first, (chooses z first).allowed, settled z hz, fun _ => rfl⟩⟩
      obtain ⟨y, same, inward, differs⟩ : ∃ y ∈ Δ.ends x, Δ.Inward y ∧ η y ≠ Δ.opp (η (Δ.opp y)) := by
        simpa [Settled] using settled
      have partner := h.partner_opp hE (chooses (Δ.opp y) (by rwa [h.first_opp, h.first_eq same])).allowed
      rw [h.opp_opp] at partner
      obtain ⟨ω, iso, follows, keeps⟩ := h.partner_extend hE partner
      exact ⟨ω, h.iso_of_piece_eq same.symm iso, fun z hz => ⟨(h.first_eq hz).trans first, keeps z (hz.trans same.symm),
        fun inward' => by rwa [h.inward_unique inward inward' (hz.trans same.symm)],
        fun settled => (differs (settled y (same.trans hz.symm) inward)).elim⟩⟩
  -- At the new level the parents have kept their bijections, so their children now agree with them.
  refine ⟨η', fun x first => ⟨(new x first).allowed.2.1, (new x first).act, (new x first).iso⟩,
    fun x first inward long => ?_⟩
  have first' := (h.first_opp x).trans first
  have settled : Settled (Δ.opp x) := fun z hz inward' => agree z ((h.first_eq hz).trans first') inward' <|
    mem_long_succ.2 ⟨_, long, h.leads_opp inward'.opp_ne hz.symm fun eq => inward.not_opp (h.opp_opp x) (eq ▸ inward')⟩
  rw [(new x first).allowed.2.2.1 inward, (new _ first').allowed.2.2.2 settled]

/-- If one end has a partner, then there are choices that agree across all curves of the trees. -/
theorem exists_agree (first : Δ.first a) (partner : Δ.Partner E a y) :
    ∃ η, ∀ x, Δ.first x → Δ.Chooses (Δ.Partner E) η x ∧ (Δ.Inward x → η x = Δ.opp (η (Δ.opp x))) := by
  have each (x) (first' : Δ.first x) : ∃ y, Δ.Partner E x y := by
    have piece {x y} (partner : Δ.Partner E x y) (z) (hz : Δ.piece z = Δ.piece x) : ∃ y, Δ.Partner E z y :=
      (h.partner_extend hE partner).elim fun _ k => ⟨_, k.2.2 z hz⟩
    exact h.spread (fun p => ∀ z, Δ.piece z = p → ∃ y, Δ.Partner E z y)
      (fun z all => (all z rfl).elim fun _ k => piece (h.partner_opp hE k))
      (first.trans first'.symm) (piece partner) x rfl
  have levels (j k : ℕ) (sum : k + j = Δ.size) : ∃ η, (∀ x, Δ.first x → Δ.Chooses (Δ.Partner E) η x) ∧
      ∀ x, Δ.first x → Δ.Inward x → Δ.opp x ∈ Δ.long k → η x = Δ.opp (η (Δ.opp x)) := by
    induction j generalizing k with
    | zero =>
      obtain rfl : k = Δ.size := sum
      refine (h.exists_chooses (R := Δ.Partner E) (fun _ _ => h.partner_act hE) (fun _ _ k => (hE.alike k.1).period)
        fun x first => ?_).imp fun _ k => ⟨k, fun _ _ inward long => (inward.opp_notMem_endless long).elim⟩
      exact (each x first).elim fun _ k => (h.partner_extend hE k).imp fun _ k => ⟨k.1, k.2.2⟩
    | succ j ih => exact (ih (k + 1) (by omega)).elim fun _ k => h.exists_agree_succ hE k.1 k.2
  exact (levels _ 0 (Nat.zero_add _)).imp fun _ k x first => ⟨k.1 x first, (k.2 x first · mem_long_zero)⟩

/-- **A stable colouring that leaves no choice on the core gives a matching,** provided that some end has a partner and
that the two classes have equally many ends. -/
theorem matches_of_forced (first : Δ.first a) (partner : Δ.Partner E a y)
    (forced : ∀ x, Δ.IsCore x → Δ.first x → Δ.Forced E x)
    (count : #(univ.filter fun x => Δ.first x = true) = #(univ.filter fun x => Δ.first x = false)) : Δ.Matches := by
  obtain ⟨η, good⟩ := h.exists_agree hE first partner
  have fits (x) (first : Δ.first x) : Δ.Fits η x := by
    obtain ⟨⟨partner, act, iso⟩, agree⟩ := good x first
    have first' := (h.first_opp x).trans first
    refine ⟨act, ?_, (hE.alike partner.1).screw, iso⟩
    obtain fixed | core | inward | outward := h.end_cases x
    · rw [fixed, (hE.alike partner.1).puncture.2 fixed]
    · exact forced _ (h.isCore_opp core) first' _ _ (good _ first').1.allowed (h.partner_opp hE partner)
    · rw [agree inward, h.opp_opp]
    · rw [(good _ first').2 outward, h.opp_opp]
  -- The map is onto because the second dual graph is connected.
  have maps : Set.MapsTo η {x | Δ.first x = true} {x | Δ.first x = false} := fun x first => (good x first).1.allowed.2
  have onto : Set.SurjOn η {x | Δ.first x = true} {x | Δ.first x = false} := fun y second => by
    have piece {x} (first : Δ.first x) (y) (same : Δ.piece y = Δ.piece (η x)) : ∃ z, Δ.first z ∧ η z = y :=
      ((fits x first).iso.bijOn.surjOn same).imp fun z => .imp_left fun hz => (h.first_eq hz).trans first
    refine h.spread (fun p => ∀ y, Δ.piece y = p → ∃ z, Δ.first z ∧ η z = y) (fun w all => ?_)
      ((maps first).trans second.symm) (piece first) y rfl
    obtain ⟨x, first, rfl⟩ := all w rfl
    exact (fits x first).opp ▸ piece ((h.first_opp x).trans first)
  refine ⟨η, ⟨maps, ?_, onto⟩, fits⟩
  simpa using injOn_of_surjOn_of_card_le η (by simpa using maps) (by simpa using onto) count.le

end Valid

end Diagram

end MappingClasses
