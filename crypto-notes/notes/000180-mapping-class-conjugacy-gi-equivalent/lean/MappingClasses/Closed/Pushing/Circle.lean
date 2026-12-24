import MappingClasses.Closed.Pushing.Defs
import MappingClasses.Cover.Lifts
import MappingClasses.Arcs.Basic
import MappingClasses.Groups.DehnNielsenBaer

/-!
# The circle of simple arcs

All cusps lie over the one puncture. So every oriented simple arc has exactly one lift that leaves a given cusp within
one turn of a given direction, and these lifts lie in the order of the circle. It follows that classes act on the circle
and keep its order. A class that fixes every point of the circle fixes every edge, and is trivial.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {γ δ φ ψ : Perm Cusp} {a b : Chord} {p q r s : Cusp}

theorem IsLift.isClosed [hT : T.IsClosed] (h : IsLift T T' φ) : T'.IsClosed :=
  ⟨h.vertices_eq ▸ hT.vertices_eq, h.genus_eq ▸ hT.two_le_genus⟩

theorem IsLift.conj_mem_contractible (h : IsLift T T' φ) (hγ : γ ∈ T.contractible) : φ * γ * φ⁻¹ ∈ T'.contractible :=
  have le : T.contractible ≤ T'.contractible.comap (MulAut.conj φ).toMonoidHom :=
    (Subgroup.closure_le _).2 fun _ ⟨mem, x, fixed⟩ => Subgroup.subset_closure ⟨h.conj_mem mem, φ x, by simp [fixed]⟩
  le hγ

namespace Triangulation

theorem contractible_le_deck : T.contractible ≤ T.deck := (Subgroup.closure_le _).2 fun _ h => h.1

theorem mem_contractible_of_apply_eq (h : γ ∈ T.deck) (fixed : γ p = p) : γ ∈ T.contractible :=
  Subgroup.subset_closure ⟨h, p, fixed⟩

variable (T) in
theorem loop_mem_contractible (p : Cusp) : T.loop p ∈ T.contractible :=
  mem_contractible_of_apply_eq (T.loop_mem p) (T.loop_apply_self p)

/-! ## Points and their lifts -/

/-- Turning about a cusp keeps the order of the directions there. -/
theorem ccw_apply_iff_of_apply_eq (hγ : γ ∈ T.deck) (fixed : γ p = p) (q r : Cusp) : Ccw p (γ q) (γ r) ↔ Ccw p q r := by
  rw [← (preservesOrder_of_mem hγ).ccw_iff (x := p) (y := q), fixed]

variable (T) in
/-- Seen from `p`, the cusp `r` comes less than a full turn after `q`. -/
def WithinTurn (p q r : Cusp) : Prop := (r = q ∨ Ccw p q r) ∧ Ccw p r (T.loop p q)

variable (T) in
theorem exists_withinTurn (hq : q ≠ p) (hr : r ≠ p) : ∃ γ ∈ T.deck, γ p = p ∧ T.WithinTurn p q (γ r) := by
  obtain ⟨k, low, high⟩ := T.exists_floor_loop hq hr
  have mem := zpow_mem (T.loop_mem p) k
  have fixed := T.zpow_loop_apply_self p k
  obtain ⟨r, rfl⟩ := (T.loop p ^ k).surjective r
  rw [zpow_add_one, Perm.mul_apply] at high
  rw [ccw_apply_iff_of_apply_eq mem fixed] at low high
  refine ⟨_, inv_mem mem, Perm.inv_eq_iff_eq.2 fixed.symm, ?_⟩
  rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  by_picture [low, high, hq]

/-- An oriented arc has at most one lift within one turn. -/
theorem WithinTurn.eq_of_sameArc (hr : T.WithinTurn p q r) (hs : T.WithinTurn p q s) (same : T.SameArc (p, r) (p, s)) :
    r = s := by
  have not_lt {r s} (hr : T.WithinTurn p q r) (hs : T.WithinTurn p q s) (same : T.SameArc (p, r) (p, s)) :
      ¬ Ccw p r s := fun lt => by
    obtain ⟨γ, mem, fixed, rfl : γ r = s⟩ := same
    obtain ⟨k, rfl⟩ := exists_eq_zpow_loop mem fixed
    have shift := ccw_apply_iff_of_apply_eq (T.loop_mem p) (T.loop_apply_self p) r q
    have ahead := T.ccw_loop lt.ne₁₂.symm
    have pos : 0 < k := (ccw_zpow_loop_iff lt.ne₁₂.symm).1 (by simpa using lt)
    have : k < 1 := (T.ccw_zpow_loop_iff lt.ne₁₂.symm).1 (by rw [zpow_one]; by_picture [hr, hs, shift, ahead])
    omega
  by_picture [not_lt hr hs same, not_lt hs hr same.symm, hr.2.ne₁₂, hs.2.ne₁₂]

private theorem withinTurn_top_iff : T.WithinTurn ⊤ 0 q ↔ q = 0 ∨ 0 < q ∧ q < T.loop ⊤ 0 := by
  by_picture [T.ccw_loop farey_base.ne.symm, le_top (a := (0 : Cusp)), le_top (a := T.loop ⊤ 0), le_top (a := q)]

theorem Circle.withinTurn (x : T.Circle) : T.WithinTurn ⊤ 0 x.chord.2 := withinTurn_top_iff.2 (x.2.imp_right (·.2))

theorem Circle.isArc (x : T.Circle) : T.IsArc x.chord :=
  x.2.elim (fun h => isArc_of_farey ((congrArg (Farey ⊤) h).mpr farey_base)) (·.1)

@[simp] theorem Circle.chord_fst (x : T.Circle) : x.chord.1 = ⊤ := rfl

@[simp] theorem point_chord (x : T.Circle) : T.point x.chord = x :=
  Subtype.ext ((Circle.withinTurn _).eq_of_sameArc x.withinTurn
    (Classical.epsilon_spec (p := fun y : T.Circle => T.SameArc x.chord y.chord) ⟨x, .refl _⟩).symm)

theorem SameArc.point_eq (h : T.SameArc a b) : T.point a = T.point b :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨h.symm.trans, h.trans⟩)

theorem point_deck_smul (hγ : γ ∈ T.deck) (a : Chord) : T.point (γ • a) = T.point a := (sameArc_smul hγ a).point_eq.symm

variable [hT : T.IsClosed] {g : Perm T.Circle} {x y : T.Circle}

variable (T) in
/-- There is only one puncture. -/
theorem exists_deck_apply (p q : Cusp) : ∃ γ ∈ T.deck, γ p = q := by
  obtain ⟨n, eq⟩ := Set.ncard_eq_one.1 (T.ncard_range_puncture.trans hT.vertices_eq)
  have all (p : Cusp) : T.puncture p = n := (Set.ext_iff.1 eq _).1 ⟨p, rfl⟩
  exact puncture_eq_iff.1 ((all p).trans (all q).symm)

variable (T) in
theorem position_mem (p : Cusp) : T.position p ∈ T.deck := (Classical.epsilon_spec (T.exists_deck_apply ⊤ p)).1

variable (T) in
@[simp] theorem position_apply_top (p : Cusp) : T.position p ⊤ = p :=
  (Classical.epsilon_spec (T.exists_deck_apply ⊤ p)).2

private theorem exists_sameArc_withinTurn (ha : a.1 ≠ a.2) (ne : q ≠ p) :
    ∃ r, T.SameArc a (p, r) ∧ T.WithinTurn p q r := by
  obtain ⟨δ, hδ, rfl⟩ := T.exists_deck_apply a.1 p
  obtain ⟨γ, hγ, fixed, within⟩ := T.exists_withinTurn ne (δ.injective.ne ha.symm)
  exact ⟨_, ⟨γ * δ, mul_mem hγ hδ, fixed, rfl⟩, within⟩

theorem IsArc.sameArc_point (h : T.IsArc a) : T.SameArc a (T.point a).chord :=
  let ⟨r, same, within⟩ := exists_sameArc_withinTurn (T := T) h.ne farey_base.ne.symm
  Classical.epsilon_spec (p := fun y : T.Circle => T.SameArc a y.chord)
    ⟨⟨r, (withinTurn_top_iff.1 within).imp_right (⟨h.congr same, ·⟩)⟩, same⟩

theorem point_eq_point_iff (ha : T.IsArc a) (hb : T.IsArc b) : T.point a = T.point b ↔ T.SameArc a b :=
  ⟨fun eq => ha.sameArc_point.trans (eq ▸ hb.sameArc_point.symm), SameArc.point_eq⟩

theorem IsArc.point_swap (h : T.IsArc a) : T.point a.swap = (T.point a).rev := h.sameArc_point.swap.point_eq

@[simp] theorem Circle.rev_rev (x : T.Circle) : x.rev.rev = x := x.isArc.swap.point_swap.symm.trans (point_chord x)

theorem Circle.rev_ne (x : T.Circle) : x.rev ≠ x := fun eq =>
  not_sameArc_swap x.isArc.ne ((point_eq_point_iff x.isArc x.isArc.swap).1 ((point_chord x).trans eq.symm))

/-- Every simple arc has a lift at `p` within one turn of any given direction. -/
theorem Circle.exists_lift (x : T.Circle) (ne : q ≠ p) :
    ∃ r, T.IsArc (p, r) ∧ T.point (p, r) = x ∧ (r = q ∨ Ccw p q r) ∧ Ccw p r (T.loop p q) :=
  let ⟨r, same, within⟩ := exists_sameArc_withinTurn (T := T) x.isArc.ne ne
  ⟨r, x.isArc.congr same, same.point_eq.symm.trans (point_chord x), within⟩

/-- The order of the circle is the order of the lifts within one turn about any cusp. -/
theorem ccw_point (hq : T.IsArc (p, q)) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (h₁ : Ccw p q r) (h₂ : Ccw p r s)
    (h₃ : Ccw p s (T.loop p q)) : Ccw (T.point (p, q)) (T.point (p, r)) (T.point (p, s)) := by
  wlog standard : (T.point (p, q)).chord = (p, q) generalizing p q r s
  · obtain ⟨γ, hγ, eq⟩ := sameArc_iff.1 hq.sameArc_point
    have l := IsLift.of_mem hγ
    rw [← point_deck_smul hγ (p, q), ← point_deck_smul hγ (p, r), ← point_deck_smul hγ (p, s)]
    exact this (hq.map l) (hr.map l) (hs.map l) (l.ccw h₁) (l.ccw h₂) (by simpa [loop_deck_apply hγ] using l.ccw h₃)
      (by rw [← point_deck_smul hγ] at eq; exact eq.symm)
  obtain rfl : ⊤ = p := congrArg Prod.fst standard
  -- The standard lift of a later arc is the given one, or lies one turn earlier than that.
  have later {z} (hz : T.IsArc (⊤, z)) (low : Ccw ⊤ q z) (high : Ccw ⊤ z (T.loop ⊤ q)) :
      (T.point (⊤, z)).chord.2 = z ∨ T.loop ⊤ (T.point (⊤, z)).chord.2 = z := by
    have first := standard ▸ (T.point (⊤, q)).withinTurn
    have within := (T.point (⊤, z)).withinTurn
    have same : T.SameArc (⊤, (T.point (⊤, z)).chord.2) (⊤, z) := hz.sameArc_point.symm
    generalize (T.point (⊤, z)).chord.2 = u at within same
    have shift := ccw_apply_iff_of_apply_eq (T.loop_mem ⊤) (T.loop_apply_self ⊤)
    dsimp only at first
    by_cases early : Ccw ⊤ u q
    · exact .inr (WithinTurn.eq_of_sameArc (by by_picture [first, within, early, shift u q, shift u 0]) ⟨.inr low, high⟩
        (.trans (.symm ⟨_, T.loop_mem ⊤, T.loop_apply_self ⊤, rfl⟩) same))
    · exact .inl (WithinTurn.eq_of_sameArc (by by_picture [first, within, early, shift q 0, high.ne₁₃])
        ⟨.inr low, high⟩ same)
  show Ccw (T.point (⊤, q)).chord.2 (T.point (⊤, r)).chord.2 (T.point (⊤, s)).chord.2
  have shift := ccw_apply_iff_of_apply_eq (T.loop_mem ⊤) (T.loop_apply_self ⊤)
  have hr := later hr h₁ (h₂.trans h₃)
  have hs := later hs (h₁.trans h₂) h₃
  have ur := (T.point (⊤, r)).withinTurn
  have us := (T.point (⊤, s)).withinTurn
  rw [standard]
  dsimp only
  generalize (T.point (⊤, r)).chord.2 = u at *
  generalize (T.point (⊤, s)).chord.2 = v at *
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · by_picture [h₁, h₂]
  · by_picture [h₁, h₂, (shift ..).1 h₃]
  · exact absurd ((shift ..).1 (h₂.trans us.2)) (by by_picture [ur.1])
  · by_picture [(shift ..).1 h₂, (shift ..).1 h₃]

end Triangulation

/-! ## Classes between two surfaces -/

namespace IsLift

open Triangulation

variable [T.IsClosed] (h : IsLift T T' φ)

theorem point_inv_smul_point (h : IsLift T T' φ) (x : T.Circle) :
    T.point (φ⁻¹ • (T'.point (φ • x.chord)).chord) = x := by
  have := h.isClosed
  rw [← ((x.isArc.map h).sameArc_point.map h.inv).point_eq, inv_smul_smul, point_chord]

/-- A class between two surfaces identifies their circles. -/
def circle : T.Circle ≃ T'.Circle where
  toFun x := T'.point (φ • x.chord)
  invFun x := T.point (φ⁻¹ • x.chord)
  left_inv := h.point_inv_smul_point
  right_inv := have := h.isClosed; h.inv.point_inv_smul_point

theorem circle_point (ha : T.IsArc a) : h.circle (T.point a) = T'.point (φ • a) :=
  (ha.sameArc_point.map h).point_eq.symm

theorem preservesOrder_circle : PreservesOrder h.circle := by
  have := h.isClosed
  have increasing {x y z : T.Circle} (xy : x.chord.2 < y.chord.2) (yz : y.chord.2 < z.chord.2) :
      Ccw (h.circle x) (h.circle y) (h.circle z) := by
    have top : z.chord.2 < ⊤ := lt_top_iff_ne_top.2 z.isArc.ne.symm
    have turn : Ccw ⊤ z.chord.2 (T.loop ⊤ x.chord.2) := by
      by_picture [x.withinTurn, z.withinTurn,
        ccw_apply_iff_of_apply_eq (T.loop_mem ⊤) (T.loop_apply_self ⊤) x.chord.2 0, T.ccw_loop (p := ⊤) x.isArc.ne.symm]
    exact ccw_point (p := φ ⊤) (x.isArc.map h) (y.isArc.map h) (z.isArc.map h) (h.ccw (.inr (.inl ⟨xy, yz.trans top⟩)))
      (h.ccw (.inr (.inl ⟨yz, top⟩))) (by simpa [h.loop_apply] using h.ccw turn)
  rintro x y z (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  exacts [increasing h₁ h₂, (increasing h₁ h₂).rotate.rotate, (increasing h₁ h₂).rotate]

theorem rev_circle (x : T.Circle) : (h.circle x).rev = h.circle x.rev :=
  have := h.isClosed
  (x.isArc.map h).point_swap.symm.trans (h.circle_point x.isArc.swap).symm

end IsLift

/-! ## The action of the classes of one surface -/

namespace Triangulation

variable [T.IsClosed] {g : Perm T.Circle}

theorem act_apply (hφ : IsLift T T φ) (x : T.Circle) : T.act φ x = T.point (φ • x.chord) := by
  have bijective : Function.Bijective fun x : T.Circle => T.point (φ x.chord.1, φ x.chord.2) := hφ.circle.bijective
  rw [act, dite_eq_left bijective]
  rfl

theorem act_eq_circle (hφ : IsLift T T φ) : T.act φ = hφ.circle := Equiv.ext (act_apply hφ)

theorem act_point (hφ : IsLift T T φ) (ha : T.IsArc a) : T.act φ (T.point a) = T.point (φ • a) :=
  act_eq_circle hφ ▸ hφ.circle_point ha

theorem act_mul (hφ : IsLift T T φ) (hψ : IsLift T T ψ) : T.act (φ * ψ) = T.act φ * T.act ψ := Equiv.ext fun x => by
  rw [Perm.mul_apply, act_apply hψ, act_point hφ (x.isArc.map hψ), act_apply (hφ.mul hψ), mul_smul]

theorem act_of_mem (h : γ ∈ T.deck) : T.act γ = 1 := Equiv.ext fun x => by
  rw [act_apply (.of_mem h), point_deck_smul h, point_chord, Perm.one_apply]

@[simp] theorem act_one : T.act 1 = 1 := act_of_mem (one_mem _)

theorem act_inv (hφ : IsLift T T φ) : T.act φ⁻¹ = (T.act φ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← act_mul hφ.inv hφ, inv_mul_cancel, act_one])

theorem act_pow (hφ : IsLift T T φ) (n : ℕ) : T.act (φ ^ n) = T.act φ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, act_mul (hφ.pow n) hφ, ih, pow_succ]

theorem act_zpow (hφ : IsLift T T φ) (n : ℤ) : T.act (φ ^ n) = T.act φ ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [act_pow hφ, act_inv (hφ.pow n)]

/-- The classes of the punctured surface act faithfully on the circle. -/
theorem act_eq_one_iff (hφ : IsLift T T φ) : T.act φ = 1 ↔ φ ∈ T.deck := by
  refine ⟨fun eq => hφ.mem_deck_of_forall_over fun e => ?_, act_of_mem⟩
  obtain ⟨x, y, lies⟩ := T.exists_over e
  have arc : T.IsArc (x, y) := isArc_of_farey lies.farey
  obtain ⟨γ, hγ, hx : γ x = φ x, hy : γ y = φ y⟩ :=
    (point_eq_point_iff arc (arc.map hφ)).1 (by rw [← act_point hφ arc, eq, Perm.one_apply])
  exact ⟨x, y, lies, hx ▸ hy ▸ lies.map hγ⟩

theorem act_eq_act_iff (hφ : IsLift T T φ) (hψ : IsLift T T ψ) : T.act φ = T.act ψ ↔ φ * ψ⁻¹ ∈ T.deck := by
  rw [← act_eq_one_iff (hφ.mul hψ.inv), act_mul hφ hψ.inv, act_inv hψ, mul_inv_eq_one]

theorem act_deck_mul (hγ : γ ∈ T.deck) (hφ : IsLift T T φ) : T.act (γ * φ) = T.act φ := by
  rw [act_mul (.of_mem hγ) hφ, act_of_mem hγ, one_mul]

theorem act_mem_mod (hφ : IsLift T T φ) : T.act φ ∈ T.mod := Subgroup.subset_closure ⟨φ, hφ, rfl⟩

/-- Every class has a lift that fixes `∞`. -/
theorem mem_mod_iff : g ∈ T.mod ↔ ∃ φ, IsLift T T φ ∧ φ ⊤ = ⊤ ∧ T.act φ = g := by
  refine ⟨fun hg => ?_, fun ⟨φ, hφ, _, eq⟩ => eq ▸ act_mem_mod hφ⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨φ, hφ, rfl⟩ := hg
    obtain ⟨γ, hγ, top⟩ := T.exists_deck_apply (φ ⊤) ⊤
    exact ⟨γ * φ, hφ.deck_mul hγ, top, act_deck_mul hγ hφ⟩
  | one => exact ⟨1, .one T, rfl, act_one⟩
  | mul _ _ _ _ hg hh =>
    obtain ⟨⟨φ, hφ, top, rfl⟩, ψ, hψ, top', rfl⟩ := And.intro hg hh
    exact ⟨φ * ψ, hφ.mul hψ, by rw [Perm.mul_apply, top', top], act_mul hφ hψ⟩
  | inv _ _ hg =>
    obtain ⟨φ, hφ, top, rfl⟩ := hg
    exact ⟨φ⁻¹, hφ.inv, Perm.inv_eq_iff_eq.2 top.symm, act_inv hφ⟩

/-- Every class keeps the cyclic order. -/
theorem preservesOrder_of_mem_mod (hg : g ∈ T.mod) : PreservesOrder g := by
  obtain ⟨φ, hφ, -, rfl⟩ := mem_mod_iff.1 hg
  exact act_eq_circle hφ ▸ hφ.preservesOrder_circle

theorem Circle.rev_apply (hg : g ∈ T.mod) (x : T.Circle) : (g x).rev = g x.rev := by
  obtain ⟨φ, hφ, -, rfl⟩ := mem_mod_iff.1 hg
  exact act_eq_circle hφ ▸ hφ.rev_circle x

theorem _root_.MappingClasses.IsLift.circle_act (h : IsLift T T' φ) (hψ : IsLift T T ψ) (x : T.Circle) :
    h.circle (T.act ψ x) = T'.act (φ * ψ * φ⁻¹) (h.circle x) := by
  have := h.isClosed
  rw [act_apply hψ, h.circle_point (x.isArc.map hψ)]
  refine .trans ?_ (act_point (h.conj hψ) (x.isArc.map h)).symm
  rw [mul_smul, mul_smul, inv_smul_smul]

end Triangulation

end MappingClasses
