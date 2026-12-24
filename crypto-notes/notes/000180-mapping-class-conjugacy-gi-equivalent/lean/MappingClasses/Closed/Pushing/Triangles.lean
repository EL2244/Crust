import MappingClasses.Closed.Pushing.Slides
import MappingClasses.Arcs.Surgery

/-!
# Sliding the puncture around a triangle

If three disjoint arcs bound a triangle, then the product of the pushes along them is trivial. To see this, multiply the
lifts of the three pushes that belong to one region. Whichever side we cross on leaving the triangle, the product
changes by the same loop around a cusp. So it is the same in all regions outside the lifts of the triangle, commutes
with the deck group, and is trivial.

It follows that the push along a path of edges depends only on its ends (`travel`). It agrees with the push along a
simple arc between them, because every simple arc that is not an edge bounds a triangle together with two shorter arcs.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Pushing

open Triangulation

variable {T : Triangulation} {E : Set Chord} {a b f g : Chord} {γ φ : Perm Cusp} {p q r : Cusp}

/-- Three lifts of arcs of a system form a counterclockwise triangle. -/
structure IsTriangle (T : Triangulation) (E : Set Chord) (p q r : Cusp) : Prop where
  lifted : T.IsLiftedSystem E
  ccw : Ccw p q r
  mem₁ : (p, q) ∈ E
  mem₂ : (q, r) ∈ E
  mem₃ : (r, p) ∈ E

theorem _root_.MappingClasses.FareyTriangle.isTriangle {T' : Triangulation} (h : FareyTriangle p q r)
    (hφ : IsLift T' T φ) :
    IsTriangle T (frameEdges φ) (φ p) (φ q) (φ r) :=
  ⟨hφ.isLiftedSystem, hφ.ccw h.ccw, by simpa [frameEdges] using h.farey, by simpa [frameEdges] using h.rotate.farey,
    by simpa [frameEdges] using h.rotate.rotate.farey⟩

namespace IsTriangle

variable (h : IsTriangle T E p q r)
include h

theorem rotate : IsTriangle T E q r p := ⟨h.lifted, h.ccw.rotate, h.mem₂, h.mem₃, h.mem₁⟩

theorem isArc : T.IsArc (p, q) := h.lifted.isArcSystem.isArc h.mem₁

theorem arcs_subset : T.arcs {(p, q)} ⊆ E := h.lifted.arcs_subset (Set.singleton_subset_iff.2 h.mem₁)

theorem sameRegion : SameRegion E (p, q) (q, r) :=
  h.lifted.sameRegion_corner h.ccw (h.lifted.not_linked h.mem₁) fun z hz => by
    by_picture [h.ccw, h.lifted.not_linked hz h.mem₃]

/-- A triangle is a region with three sides. -/
theorem eq_of_sameRegion (hf : f ∈ E) (same : SameRegion E (p, q) f) : f = (p, q) ∨ f = (q, r) ∨ f = (r, p) := by
  have h₁ := (same _ h.mem₁).1 (onLeft_self _)
  have h₂ := (h.sameRegion.symm.trans same _ h.mem₂).1 (onLeft_self _)
  have h₃ := (h.rotate.rotate.sameRegion.trans same _ h.mem₃).1 (onLeft_self _)
  simp only [OnLeft, Prod.ext_iff] at h₁ h₂ h₃ ⊢
  by_picture [h.ccw, h₁, h₂, h₃, h.lifted.not_linked hf h.mem₁, h.lifted.not_linked hf h.mem₂,
    h.lifted.not_linked hf h.mem₃]

theorem not_sameArc : ¬ T.SameArc (p, q) (q, r) := fun same => by
  obtain ⟨γ, hγ, hp : γ p = q, hq : γ q = r⟩ := same
  have region := h.lifted.sameRegion_smul h.sameRegion hγ
  have := h.eq_of_sameRegion (h.lifted.apply_mem hγ h.mem₂)
    (h.sameRegion.trans (by simpa only [smul_chord, hp, hq] using region))
  have hr : γ r = p := by simpa [hq, h.ccw.ne₁₃.symm, h.ccw.ne₂₃.symm] using this
  exact h.ccw.ne₁₂ ((apply_eq_of_pow_apply_eq hγ (n := 3) (by omega) (by simp [pow_succ, hp, hq, hr])).symm.trans hp)

variable [T.IsClosed]

/-- With one puncture, no triangle is folded. -/
theorem notMem_arcs : (q, r) ∉ T.arcs {(p, q)} := by
  rintro ⟨_, rfl, same | same⟩
  · exact h.not_sameArc same
  obtain ⟨s, arc, eq, within⟩ := (T.point (r, p)).exists_lift h.ccw.ne₂₃.symm
  have third := (point_eq_point_iff h.rotate.rotate.isArc arc).1 eq.symm
  have wide : ¬ T.WithinTurn q r p := fun within =>
    h.ccw.ne₁₃ (within.eq_of_sameArc ⟨.inl rfl, T.ccw_loop h.ccw.ne₂₃.symm⟩ same)
  obtain rfl : s = r := by
    by_picture [h.ccw, wide, within, h.lifted.not_linked h.mem₃ (h.lifted.mem_of_sameArc third h.mem₃)]
  exact h.rotate.not_sameArc third.symm

theorem notMem_arcs' : (r, p) ∉ T.arcs {(p, q)} := by
  rintro ⟨_, rfl, same | same⟩
  exacts [h.rotate.rotate.notMem_arcs ⟨_, rfl, .inl same.symm⟩,
    h.rotate.rotate.notMem_arcs ⟨_, rfl, .inr same.symm.swap⟩]

/-- The other two sides run inside the region on the left of the first. -/
private theorem sameRegion_others :
    SameRegion (T.arcs {(p, q)}) (p, q) (r, q) ∧ SameRegion (T.arcs {(p, q)}) (p, q) (p, r) :=
  ⟨(h.sameRegion.mono h.arcs_subset).trans (h.isArc.lifted.sameRegion_swap h.ccw.ne₂₃
      (fun he => h.lifted.not_linked h.mem₂ (h.arcs_subset he)) h.notMem_arcs),
    (h.rotate.rotate.sameRegion.symm.mono h.arcs_subset).trans (h.isArc.lifted.sameRegion_swap h.ccw.ne₁₃.symm
      (fun he => h.lifted.not_linked h.mem₃ (h.arcs_subset he)) h.notMem_arcs')⟩

end IsTriangle

variable [T.IsClosed]

variable (T) in
/-- The lift of the push along `a` for the region of the flag `f`. -/
private def slideAt (a f : Chord) : Perm Cusp :=
  T.slideOn a (Classical.epsilon fun b => b ∈ T.arcs {a} ∧ SameRegion (T.arcs {a}) b f)

private theorem slideAt_eq (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) (same : SameRegion (T.arcs {a}) b f) :
    slideAt T a f = T.slideOn a b :=
  have spec := Classical.epsilon_spec (p := fun b => b ∈ T.arcs {a} ∧ SameRegion (T.arcs {a}) b f) ⟨b, hb, same⟩
  ha.slideOn_congr spec.1 hb (spec.2.trans same.symm)

private theorem IsTriangle.slideAt_conj (h : IsTriangle T E p q r) (outer : g = (q, p) ∨ g = (r, q) ∨ g = (p, r))
    (hγ : γ ∈ T.deck) (same : SameRegion E f (γ • g)) : slideAt T (p, q) f = γ * slideAt T (p, q) g * γ⁻¹ := by
  obtain ⟨b, hb, region⟩ : ∃ b ∈ T.arcs {(p, q)}, SameRegion (T.arcs {(p, q)}) b g := by
    rcases outer with rfl | rfl | rfl
    exacts [⟨_, swap_mem_arcs (self_mem_arcs _), .refl _⟩, ⟨_, self_mem_arcs _, h.sameRegion_others.1⟩,
      ⟨_, self_mem_arcs _, h.sameRegion_others.2⟩]
  rw [slideAt_eq h.isArc hb region, ← h.isArc.slideOn_smul hb hγ]
  exact slideAt_eq h.isArc (h.isArc.lifted.apply_mem hγ hb)
    ((h.isArc.lifted.sameRegion_smul region hγ).trans (same.mono h.arcs_subset).symm)

/-- The lifts of the first push just outside the three sides, and how the lift inside moves past a loop. -/
private theorem IsTriangle.slideAt_outer (h : IsTriangle T E p q r) :
    slideAt T (p, q) (q, p) = (T.loop p)⁻¹ * T.slideOn (p, q) (p, q) ∧
      slideAt T (p, q) (r, q) = T.slideOn (p, q) (p, q) ∧ slideAt T (p, q) (p, r) = T.slideOn (p, q) (p, q) ∧
      ∀ φ, T.slideOn (p, q) (p, q) * ((T.loop q)⁻¹ * φ) = (T.loop p)⁻¹ * (T.slideOn (p, q) (p, q) * φ) := by
  have self := self_mem_arcs (T := T) (p, q)
  refine ⟨(slideAt_eq h.isArc (swap_mem_arcs self) (.refl _)).trans (h.isArc.slideOn_swap (.refl _)),
    slideAt_eq h.isArc self h.sameRegion_others.1, slideAt_eq h.isArc self h.sameRegion_others.2, fun φ => ?_⟩
  have := (h.isArc.isLift_slideOn self).loop_apply q
  rw [show T.slideOn (p, q) (p, q) q = p from congrArg Prod.snd (h.isArc.slideOn_smul_self (.refl _))] at this
  simp [this, mul_assoc]

/-- **The triangle relation.** Pushing the puncture around a triangle does nothing. -/
theorem IsTriangle.slide_mul (h : IsTriangle T (T.arcs {(p, q), (q, r), (r, p)}) p q r) :
    T.slide (p, q) * T.slide (q, r) * T.slide (r, p) = 1 := by
  have h' := h.rotate
  have h'' := h'.rotate
  set I : Set Chord := {(p, q), (q, r), (r, p)}
  set L := (T.loop p)⁻¹ * (T.slideOn (p, q) (p, q) * T.slideOn (q, r) (q, r) * T.slideOn (r, p) (r, p))
  have outer {s : Chord} (hs : s.swap ∈ I) : s = (q, p) ∨ s = (r, q) ∨ s = (p, r) :=
    hs.imp (congrArg Prod.swap) (.imp (congrArg Prod.swap) (congrArg Prod.swap))
  -- Just outside each of the three sides, the product of the lifts is `L`.
  have product {s : Chord} (hs : s.swap ∈ I) : slideAt T (p, q) s * slideAt T (q, r) s * slideAt T (r, p) s = L := by
    rcases outer hs with rfl | rfl | rfl <;>
      simp only [L, h.slideAt_outer, h'.slideAt_outer, h''.slideAt_outer, mul_assoc]
  -- The sides of the triangle are three different arcs.
  have different {γ s} (hγ : γ ∈ T.deck) (hs : s ∈ I ∨ s.swap ∈ I) (image : γ • s ∈ I) : γ = 1 := by
    have first {p q r} (h : IsTriangle T (T.arcs I) p q r) (eq : γ • s = (p, q))
        (hs : (s = (p, q) ∨ s = (q, r) ∨ s = (r, p)) ∨ s = (q, p) ∨ s = (r, q) ∨ s = (p, r)) : γ = 1 := by
      have same := (eq ▸ sameArc_smul hγ s).symm
      have mem := same.mem_arcs (self_mem_arcs _)
      rcases hs with (rfl | rfl | rfl) | rfl | rfl | rfl
      · exact eq_one_of_mem_deck hγ h.ccw.ne₁₂ (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      all_goals exfalso
      exacts [h.notMem_arcs mem, h.notMem_arcs' mem, not_sameArc_swap h.ccw.ne₁₂ same,
        h.notMem_arcs (swap_mem_arcs mem), h.notMem_arcs' (swap_mem_arcs mem)]
    have hs : (s = (p, q) ∨ s = (q, r) ∨ s = (r, p)) ∨ _ := hs.imp_right outer
    rcases image with eq | eq | eq
    exacts [first h eq hs, first h' eq (hs.imp .rotate .rotate),
      first h'' eq (hs.imp (·.rotate.rotate) (·.rotate.rotate))]
  -- The deck group is generated by elements that take one of these places into the region of another.
  have commutes : T.deck ≤ Subgroup.centralizer {L} := by
    have sub : {s | s ∈ I ∨ s.swap ∈ I} ⊆ T.arcs I :=
      fun s hs => hs.elim (subset_arcs ·) (swap_mem_arcs <| subset_arcs ·)
    have inside {s f} (hs : s ∈ I) (hf : f ∈ T.arcs I) (same : SameRegion (T.arcs I) s f) : f ∈ I := by
      rcases hs with rfl | rfl | rfl <;> refine h.eq_of_sameRegion hf (.trans ?_ same)
      exacts [.refl _, h.sameRegion, h''.sameRegion.symm]
    refine h.lifted.deck_le (f := (p, q)) (.inl (.inl rfl)) sub (fun _ => Or.symm)
      (fun e ⟨s, hs, same⟩ => same.elim (⟨s, .inl hs, ·⟩) (⟨s.swap, .inr hs, ·⟩)) fun s hs s' hs' γ hγ same => ?_
    rcases hs with hs | hs
    · exact different hγ hs' (inside hs (h.lifted.apply_mem hγ (sub hs')) same) ▸ one_mem _
    rcases hs' with hs' | hs'
    · have back := h.lifted.sameRegion_smul same.symm (inv_mem hγ)
      rw [inv_smul_smul] at back
      exact inv_eq_one.1 (different (inv_mem hγ) (.inr hs)
        (inside hs' (h.lifted.apply_mem (inv_mem hγ) (sub (.inr hs))) back)) ▸ one_mem _
    rintro _ rfl
    conv_lhs => rw [← product hs, h.slideAt_conj (outer hs') hγ same, h'.slideAt_conj (outer hs').rotate hγ same,
      h''.slideAt_conj (outer hs').rotate.rotate hγ same]
    simp [← product hs', mul_assoc]
  have trivial : L = 1 := T.eq_of_conj_eq fun γ hγ => by simp [show L * γ = γ * L from commutes hγ L rfl]
  have l := h.isArc.isLift_slideOn (self_mem_arcs _)
  have l' := h'.isArc.isLift_slideOn (self_mem_arcs _)
  have l'' := h''.isArc.isLift_slideOn (self_mem_arcs _)
  rw [← h.isArc.act_slideOn (self_mem_arcs _), ← h'.isArc.act_slideOn (self_mem_arcs _),
    ← h''.isArc.act_slideOn (self_mem_arcs _), ← act_mul l l', ← act_mul (l.mul l') l'',
    ← act_deck_mul (inv_mem (T.loop_mem p)) ((l.mul l').mul l'')]
  exact (congrArg T.act trivial).trans act_one

/-- The same for a triangle of either orientation. -/
theorem slide_mul_slide (hA : T.IsArcSystem {(p, q), (q, r), (p, r)}) :
    T.slide (p, q) * T.slide (q, r) = T.slide (p, r) := by
  have hE := hA.lifted
  have pq : (p, q) ∈ T.arcs {(p, q), (q, r), (p, r)} := subset_arcs (.inl rfl)
  have qr : (q, r) ∈ T.arcs {(p, q), (q, r), (p, r)} := subset_arcs (.inr (.inl rfl))
  have pr : (p, r) ∈ T.arcs {(p, q), (q, r), (p, r)} := subset_arcs (.inr (.inr rfl))
  generalize T.arcs {(p, q), (q, r), (p, r)} = E at hE pq qr pr
  have swap {p q} (h : (p, q) ∈ E) : T.slide (q, p) = (T.slide (p, q))⁻¹ := (hE.isArcSystem.isArc h).slide_swap
  have positive {p q r} (ccw : Ccw p q r) (pq : (p, q) ∈ E) (qr : (q, r) ∈ E) (pr : (p, r) ∈ E) :
      T.slide (p, q) * T.slide (q, r) = T.slide (p, r) := by
    rw [← mul_inv_eq_one, ← swap pr]
    refine IsTriangle.slide_mul
      ⟨(hE.isArcSystem.mono ?_).lifted, ccw, subset_arcs (.inl rfl), subset_arcs (.inr (.inl rfl)),
      subset_arcs (.inr (.inr rfl))⟩
    rintro _ (rfl | rfl | rfl)
    exacts [pq, qr, hE.swap_mem pr]
  rcases ccw_or_ccw (hE.ne pq) (hE.ne qr) (hE.ne pr) with ccw | ccw
  · exact positive ccw pq qr pr
  · rw [← positive ccw (hE.swap_mem pq) pr qr, swap pq, mul_inv_cancel_left]

theorem _root_.MappingClasses.FareyTriangle.slide_mul (h : FareyTriangle p q r) :
    T.slide (p, q) * T.slide (q, r) = T.slide (p, r) := by
  have edges : ∀ a ∈ ({(p, q), (q, r), (p, r)} : Set Chord), Farey a.1 a.2 := by
    rintro _ (rfl | rfl | rfl)
    exacts [h.farey, h.rotate.farey, h.rotate.rotate.farey.symm]
  exact slide_mul_slide ⟨fun a ha => (edges a ha).ne, fun a ha b hb => apart_of_farey (edges a ha) (edges b hb)⟩

/-! ## Pushing from any cusp to any other -/

variable (T) in
/-- The triangles form a tree, so the pushes along edges are the differences of a function on the cusps. -/
theorem exists_travel : ∃ Q : Cusp → Perm T.Circle, ∀ p q, Farey p q → Q q = Q p * T.slide (p, q) := by
  have swap {p q} (h : Farey p q) : T.slide (q, p) = (T.slide (p, q))⁻¹ := (isArc_of_farey (a := (p, q)) h).slide_swap
  obtain ⟨F, -, rev, next⟩ := farey_base.exists_rec (1 : Perm T.Circle) (fun p q g => g * T.slide (p, q))
    (fun p q g => g * T.slide (p, q)) (fun p q g h => by simp [swap h])
    fun p q r g h => by simp only [mul_assoc g, h.slide_mul, swap h.rotate.rotate.farey, inv_mul_cancel, mul_one]
  -- The value on an edge depends only on its initial cusp.
  have turn {p q b} (hb : Farey p b) (hq : Farey p q) (ccw : Ccw p q b) : F p q = F p b := by
    have step {p q r} (h : FareyTriangle p q r) : F p q = F p r := by
      rw [rev r p h.rotate.rotate.farey, next r p q h.rotate.rotate]
    refine Farey.induction_towards (P := fun x y => x = p → F x y = F p b) (fun _ _ h eq => eq ▸ step h)
      (fun _ _ _ h _ ih eq => (step h).trans (ih eq)) ?_ hq ccw rfl
    rintro x y z h beyond - rfl
    exfalso
    by_picture [h.ccw, beyond, hb.not_linked h.rotate.farey]
  choose b hb using exists_farey
  have same {p q} (h : Farey p q) : F p q = F p (b p) := by
    rcases ccw_trichotomy h.ne.symm (hb p).ne.symm with ccw | rfl | ccw
    exacts [turn (hb p) h ccw, rfl, (turn h (hb p) ccw).symm]
  exact ⟨fun p => F p (b p), fun p q h => by simp only [← same h, ← same h.symm, rev p q h]⟩

variable (T) in
/-- The push along any path of edges from `p` to `q`. -/
def travel (p q : Cusp) : Perm T.Circle := ((exists_travel T).choose p)⁻¹ * (exists_travel T).choose q

theorem travel_mul (p q r : Cusp) : travel T p q * travel T q r = travel T p r := by simp [travel, mul_assoc]

@[simp] theorem travel_self (p : Cusp) : travel T p p = 1 := inv_mul_cancel _

theorem travel_eq_slide (ha : T.IsArc a) : travel T a.1 a.2 = T.slide a :=
  ha.induction (P := fun a => travel T a.1 a.2 = T.slide a)
    (fun p q h => inv_mul_eq_of_eq_mul ((exists_travel T).choose_spec p q h))
    fun p q r hA _ h₁ h₂ => by rw [← slide_mul_slide hA, ← h₁, ← h₂, travel_mul]

theorem travel_apply (hφ : IsLift T T φ) (p q : Cusp) :
    travel T (φ p) (φ q) = T.act φ * travel T p q * (T.act φ)⁻¹ := by
  induction farey_connected p q with
  | refl => simp
  | @tail q r _ edge ih =>
    have arc : T.IsArc (q, r) := isArc_of_farey edge
    rw [← travel_mul _ (φ q), ← travel_mul p q r, ih, show travel T (φ q) (φ r) = _ from travel_eq_slide (arc.map hφ),
      travel_eq_slide arc, arc.slide_smul hφ]
    simp [mul_assoc]

/-- The push from `p` to `q` has a lift that brings `q` back to `p`, and acts trivially on the fundamental group of the
closed surface. -/
theorem exists_lift_travel (p q : Cusp) :
    ∃ φ, IsLift T T φ ∧ φ q = p ∧ T.act φ = travel T p q ∧ ∀ γ ∈ T.deck, φ * γ * φ⁻¹ * γ⁻¹ ∈ T.contractible := by
  induction farey_connected p q with
  | refl => exact ⟨1, .one T, rfl, by simp, by simp⟩
  | @tail q r _ edge ih =>
    obtain ⟨φ, hφ, rfl, eq, trivial⟩ := ih
    have arc : T.IsArc (q, r) := isArc_of_farey edge
    have lift := arc.isLift_slideOn (self_mem_arcs _)
    refine ⟨_, hφ.mul lift, congrArg (φ ·.2) (arc.slideOn_smul_self (.refl _)), ?_, fun γ hγ => ?_⟩
    · rw [act_mul hφ lift, eq, arc.act_slideOn (self_mem_arcs _), ← travel_eq_slide arc, travel_mul]
    · simpa [mul_assoc] using mul_mem (hφ.conj_mem_contractible (arc.slideOn_conj hγ)) (trivial γ hγ)

end Pushing

end MappingClasses
