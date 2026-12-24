import MappingClasses.Closed.Pieces.Canonical

/-!
# Classes of closed surfaces as isomorphisms of their fundamental groups

A class between two surfaces identifies their circles, and so the fundamental groups that act on them. The isomorphism
determines the map of the circles, because it takes the push along a wall to the push along its image. So conjugacy of
classes can be read off these isomorphisms, which is the form that Lemma 7.7 needs.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T T' T'' : Triangulation} [T.IsClosed] {φ ψ f f' γ δ : Perm Cusp} {x y : T.Circle}

/-- Filling in the puncture, on fundamental groups. -/
def Triangulation.fill (T : Triangulation) [T.IsClosed] : T.deck →* T.pi :=
  .mk' (fun γ => ⟨_, push_mem_pi γ.2⟩) fun γ δ => Subtype.ext (push_mul γ.2 δ.2)

namespace IsLift

theorem circle_eq_act (h : IsLift T T φ) (x : T.Circle) : h.circle x = T.act φ x := (act_apply h x).symm

theorem circle_comp [T'.IsClosed] (hψ : IsLift T' T'' ψ) (hφ : IsLift T T' φ) (x : T.Circle) :
    (hψ.mul hφ).circle x = hψ.circle (hφ.circle x) :=
  (hψ.circle_point (x.isArc.map hφ)).symm

theorem conj_circle_mem_pi (h : IsLift T T' φ) (p : T.pi) : h.circle.permCongr p.1 ∈ T'.pi := by
  obtain ⟨ψ, hψ, -, eq⟩ := mem_mod_iff.1 (pi_le_mod p.2)
  rw [show h.circle.permCongr p.1 = T'.act (φ * ψ * φ⁻¹) from Equiv.ext fun x => by simp [← eq, h.circle_act hψ]]
  exact h.act_conj_mem_pi hψ (eq ▸ p.2)

/-- The action of a class on the fundamental groups of the closed surfaces. -/
def onPi (h : IsLift T T' φ) : T.pi ≃* T'.pi where
  toFun p := ⟨_, h.conj_circle_mem_pi p⟩
  invFun p := ⟨h.circle.permCongr.symm p.1, have := h.isClosed; h.inv.conj_circle_mem_pi p⟩
  left_inv p := Subtype.ext (h.circle.permCongr.symm_apply_apply p.1)
  right_inv p := Subtype.ext (h.circle.permCongr.apply_symm_apply p.1)
  map_mul' p q := Subtype.ext (h.circle.permCongr_mul p.1 q.1)

@[simp] theorem onPi_circle (h : IsLift T T' φ) (p : T.pi) (x : T.Circle) :
    (h.onPi p).1 (h.circle x) = h.circle (p.1 x) :=
  congrArg (fun x => h.circle (p.1 x)) (h.circle.symm_apply_apply x)

theorem onPi_eq (h : IsLift T T' φ) {p : T.pi} {q : Perm T'.Circle} (eq : ∀ x, h.circle (p.1 x) = q (h.circle x)) :
    (h.onPi p).1 = q :=
  Equiv.ext fun y => by
    obtain ⟨x, rfl⟩ := h.circle.surjective y
    rw [onPi_circle, eq]

theorem onPi_val (h : IsLift T T φ) (p : T.pi) : (h.onPi p).1 = T.act φ * p.1 * (T.act φ)⁻¹ :=
  h.onPi_eq fun x => by simp [circle_eq_act]

theorem onPi_comp [T'.IsClosed] (hψ : IsLift T' T'' ψ) (hφ : IsLift T T' φ) :
    ⇑(hψ.mul hφ).onPi = hψ.onPi ∘ hφ.onPi :=
  funext fun p => Subtype.ext (onPi_eq _ fun x => by simp [circle_comp hψ hφ])

theorem onPi_iterate (h : IsLift T T φ) : ∀ n, h.onPi^[n] = (h.pow n).onPi
  | 0 => funext fun p => Subtype.ext (by simp [onPi_val])
  | n + 1 => funext fun p => Subtype.ext <| by
    rw [Function.iterate_succ_apply, onPi_iterate h n, onPi_val, onPi_val, onPi_val, act_pow h, act_pow h]
    group

private theorem exists_apply_top (h : IsLift T T' φ) :
    ∃ δ, ∃ hδ : δ ∈ T'.deck, δ (φ ⊤) = ⊤ ∧ ∀ x, ((IsLift.of_mem hδ).mul h).circle x = h.circle x := by
  have := h.isClosed
  obtain ⟨δ, hδ, top⟩ := T'.exists_deck_apply (φ ⊤) ⊤
  exact ⟨δ, hδ, top, fun x => by rw [circle_comp (.of_mem hδ) h, circle_eq_act, act_of_mem hδ, Perm.one_apply]⟩

/-- Up to an inner automorphism, `onPi` is induced by the action on the groups of the punctured surfaces. -/
theorem exists_onPi_push (h : IsLift T T' φ) : ∃ z : T'.pi, ∀ γ ∈ T.deck, ∀ p : T.pi, p.1 = T.push γ →
    (h.onPi p).1 = z.1 * T'.push (φ * γ * φ⁻¹) * z.1⁻¹ := by
  have := h.isClosed
  obtain ⟨δ, hδ, top, same⟩ := h.exists_apply_top
  refine ⟨⟨_, push_mem_pi hδ⟩, fun γ hγ p eq => h.onPi_eq fun x => ?_⟩
  rw [eq, ← same, circle_push _ top hγ, same, ← push_deck_conj hδ (h.conj_mem hγ)]
  simp only [mul_assoc, mul_inv_rev]

/-- A class takes the push along an arc to the push along its image. -/
theorem onPi_push_wall (h : IsLift T T' φ) {p : T.pi} (eq : p.1 = x.push) : (h.onPi p).1 = (h.circle x).push := by
  have := h.isClosed
  obtain ⟨δ, hδ, top, same⟩ := h.exists_apply_top
  have lift := (IsLift.of_mem hδ).mul h
  have wall : T'.wall ((δ * φ) • x.chord) = lift.circle x := by
    show T'.wall (δ (φ ⊤), _) = T'.point (δ (φ ⊤), _)
    rw [top, wall_top]
  refine h.onPi_eq fun y => ?_
  rw [eq, ← same, ← same, ← same, Circle.push, lift.circle_push top (T.position_mem _), ← wall,
    (x.isArc.map lift).push_wall (lift.conj_mem (T.position_mem x.chord.2)) (by simp [smul_chord])]

theorem sameCurve_circle (h : IsLift T T' φ) : (h.circle x).SameCurve (h.circle y) ↔ x.SameCurve y := by
  refine ⟨fun ⟨q, hq, eq⟩ => ?_, fun ⟨p, hp, eq⟩ => ⟨_, (h.onPi ⟨p, hp⟩).2, by simp [eq]⟩⟩
  obtain ⟨p, e⟩ := h.onPi.surjective ⟨q, hq⟩
  exact ⟨p, p.2, h.circle.injective (by rw [← onPi_circle, e, eq])⟩

/-- The conjugators are the classes that conjugate the actions on the fundamental groups, up to an inner
automorphism. -/
theorem closedConjugates_iff (h : IsLift T T' ψ) [T'.IsClosed] (hf : IsLift T T f) (hf' : IsLift T' T' f') :
    ClosedConjugates T T' ψ f f' ↔ ∃ z, ∀ p, h.onPi (hf.onPi p) = z * hf'.onPi (h.onPi p) * z⁻¹ := by
  have lift := (h.conj hf).mul hf'.inv
  have key (p) : h.onPi (hf.onPi p) = lift.onPi (hf'.onPi (h.onPi p)) := by
    have := congrFun (lift.onPi_comp (hf'.mul h)) p
    rw [hf'.onPi_comp h] at this
    refine (congrFun (h.onPi_comp hf) p).symm.trans (Eq.trans ?_ this)
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  simp only [key]
  refine ⟨fun conj => ⟨⟨_, conj.mem⟩, fun p => Subtype.ext (lift.onPi_val _)⟩, fun ⟨z, eq⟩ => ⟨h, ?_⟩⟩
  refine Set.mem_of_eq_of_mem (Equiv.ext fun x => Circle.push_injective ?_) z.2
  have := congrArg Subtype.val (eq (h.onPi.symm (hf'.onPi.symm ⟨_, x.push_mem_pi⟩)))
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, onPi_val] at this
  rwa [Circle.push_apply (act_mem_mod lift), Circle.push_apply (pi_le_mod z.2)]

end IsLift

/-- A conjugator takes finite orbits to finite orbits. -/
theorem ClosedConjugates.closedFiniteOrbit_circle (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f)
    (hf' : IsLift T' T' f') (x : T.Circle) : T'.ClosedFiniteOrbit f' (h.isLift.circle x) ↔ T.ClosedFiniteOrbit f x := by
  have := h.isLift.isClosed
  have conj := h.isLift.conj hf
  have power : T'.IsClosedPower (ψ * f * ψ⁻¹) f' :=
    ⟨conj, 1, Nat.one_pos, _, h.mem, by rw [pow_one, ← act_mul (conj.mul hf'.inv) hf', inv_mul_cancel_right]⟩
  rw [← power.closedFiniteOrbit_iff hf']
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← act_pow conj, conj_pow, ← h.isLift.circle_act (hf.pow n), act_pow hf]
  exact h.isLift.sameCurve_circle

/-- A conjugator takes the canonical system to the canonical system. -/
theorem ClosedConjugates.circle_mem_closedCrs (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f)
    (hf' : IsLift T' T' f') (x : T.Circle) : h.isLift.circle x ∈ T'.closedCrs f' ↔ x ∈ T.closedCrs f := by
  have finite := h.closedFiniteOrbit_circle hf hf'
  refine and_congr (finite x) (h.isLift.circle.surjective.forall.trans (forall_congr' fun y => ?_))
  simp only [finite, Circle.Transverse, h.isLift.rev_circle, h.isLift.preservesOrder_circle.linked_iff]

end MappingClasses
