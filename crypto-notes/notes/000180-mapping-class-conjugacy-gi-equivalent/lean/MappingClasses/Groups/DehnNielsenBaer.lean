import MappingClasses.Groups.Degree
import MappingClasses.Arcs.Crossings

/-!
# The theorem of Dehn, Nielsen and Baer

The classes between two punctured surfaces are the isomorphisms of their fundamental groups that keep the peripheral
loops. With our definition of a class, what has to be shown is that such an isomorphism keeps the cyclic order of the
cusps. We prove this by comparing areas. If the surfaces have equally many triangles, the degree formula leaves no room
for a triangle to be turned over. The inverse homomorphism serves only to show that the areas are equal.

The paper does not use this theorem. For us it takes the place of drawing a homeomorphism.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

variable {T T' : Triangulation} {φ : Perm Cusp}

/-- An equivariant map of the cusps that keeps the order is onto. The images of the edges lie over finitely many arcs,
so only finitely many of them cross any chord. -/
theorem bijective_of_equivariant {φ : Cusp → Cusp} (order : PreservesOrder φ)
    (equivariant : ∀ γ ∈ T.deck, ∃ γ' ∈ T'.deck, ∀ x, φ (γ x) = γ' (φ x)) : Function.Bijective φ := by
  refine ⟨order.injective, order.surjective_of_finite fun a b => ?_⟩
  choose x y lies using T.exists_over
  have finite := Set.finite_iUnion fun e => T'.finite_sameArc_linked (φ (x e), φ (y e)) a b
  refine (finite.preimage (order.injective.prodMap order.injective).injOn).subset fun E ⟨edge, linked⟩ => ?_
  obtain ⟨γ, hγ, hx, hy⟩ := (lies _).exists_deck (T.over_under edge)
  obtain ⟨γ', hγ', eq⟩ := equivariant γ hγ
  exact Set.mem_iUnion.2
    ⟨T.under E.1 E.2, ⟨γ', hγ', (eq _).symm.trans (congrArg φ hx), (eq _).symm.trans (congrArg φ hy)⟩, linked⟩

namespace IsPeripheralHom

variable {h : Perm Cusp → Perm Cusp}

/-- Kneser's inequality: a map of positive degree cannot raise the area. -/
theorem size_le (hh : IsPeripheralHom T T' h) : T'.size ≤ T.size := by
  obtain ⟨D, -⟩ := T.exists_isPolygon
  obtain ⟨s, hs⟩ := T.exists_isTransversal
  obtain ⟨d, pos, degree⟩ := hh.exists_degree hs
  have : (d * T'.size : ℤ) ≤ T.size := by
    simpa [hh.sum_orientation hs degree] using sum_le_sum (s := univ) fun e _ => D.orientation_le hh.onCusps e
  exact (Nat.le_mul_of_pos_left _ pos).trans (by exact_mod_cast this)

/-- Between surfaces of the same area, every triangle keeps its orientation and the degree is `1`. -/
theorem degree_one (hh : IsPeripheralHom T T' h) (size : T.size ≤ T'.size) : PreservesOrder hh.onCusps ∧
    ∀ x y, T'.puncture (hh.onCusps x) = T'.puncture (hh.onCusps y) → T.puncture x = T.puncture y := by
  obtain ⟨D, -⟩ := T.exists_isPolygon
  obtain ⟨s, hs⟩ := T.exists_isTransversal
  obtain ⟨d, pos, degree⟩ := hh.exists_degree hs
  have defect : ∑ e, (1 - D.orientation hh.onCusps e) = T.size - (d * T'.size : ℕ) := by
    simp [sum_sub_distrib, hh.sum_orientation hs degree]
  have nonneg (e) (_ : e ∈ univ) : 0 ≤ 1 - D.orientation hh.onCusps e := sub_nonneg.2 (D.orientation_le _ e)
  have large := Nat.le_mul_of_pos_left T'.size pos
  refine ⟨preservesOrder_of_triangles fun x y z t => ?_, fun x y same => ?_⟩
  · obtain ⟨e, lies⟩ : ∃ e, T.Over x y e := ⟨_, T.over_under t.farey⟩
    obtain ⟨γ, hγ, rfl, rfl⟩ := (D.lies_over e).exists_deck lies
    obtain rfl := t.unique ((D.triangle e).map (T.deck_le_modular hγ))
    have one : 1 ≤ D.orientation hh.onCusps e := by have := single_le_sum nonneg (mem_univ e); omega
    simp only [hh.onCusps_apply hγ, T'.ccw_apply_iff (hh.mem γ hγ)]
    by_contra turned
    rw [Domain.orientation, ite_eq_right turned] at one
    split at one <;> omega
  · have one : d ≤ 1 := Nat.le_of_mul_le_mul_right (by have := sum_nonneg nonneg; omega) T'.size_pos
    have map {p x : Cusp} (eq : T.puncture p = T.puncture x) :
        T'.puncture (hh.onCusps p) = T'.puncture (hh.onCusps x) := by
      obtain ⟨γ, hγ, rfl⟩ := T.puncture_eq_iff.1 eq
      rw [hh.onCusps_apply hγ, T'.puncture_deck_apply (hh.mem γ hγ)]
    obtain ⟨p, ⟨hp, px⟩, -⟩ := hs x
    obtain ⟨q, ⟨hq, qy⟩, -⟩ := hs y
    rw [← px, ← qy, card_le_one.1 ((degree (hh.onCusps y)).trans_le one) p (mem_filter.2 ⟨hp, (map px).trans same⟩) q
      (mem_filter.2 ⟨hq, map qy⟩)]

/-- If the area does not drop, a peripheral homomorphism comes from a mapping class. -/
theorem exists_isLift (hh : IsPeripheralHom T T' h) (size : T.size ≤ T'.size) :
    ∃ φ, IsLift T T' φ ∧ ∀ γ ∈ T.deck, φ * γ * φ⁻¹ = h γ := by
  obtain ⟨order, punctures⟩ := hh.degree_one size
  let φ : Perm Cusp := .ofBijective hh.onCusps <|
    bijective_of_equivariant order fun γ hγ => ⟨h γ, hh.mem γ hγ, hh.onCusps_apply hγ⟩
  have conj (γ) (hγ : γ ∈ T.deck) : φ * γ * φ⁻¹ = h γ := mul_inv_eq_of_eq_mul (Equiv.ext (hh.onCusps_apply hγ))
  refine ⟨φ, ⟨fun ccw => order ccw, fun γ => ⟨fun mem => ?_, fun hγ => conj γ hγ ▸ hh.mem γ hγ⟩⟩, conj⟩
  -- The image of the deck group has the same orbits of cusps as the whole group, and the same stabilizers.
  obtain ⟨δ, hδ, fixed⟩ := T.puncture_eq_iff.1 <| punctures (γ ⊤) ⊤ <|
    show T'.puncture (φ (γ ⊤)) = T'.puncture (φ ⊤) by simpa using T'.puncture_deck_apply mem (φ ⊤)
  obtain ⟨k, eq⟩ := T'.exists_eq_zpow_loop (γ := φ * (δ * γ) * φ⁻¹) (p := φ ⊤)
    (by simpa [← conj δ hδ, mul_assoc] using mul_mem (hh.mem δ hδ) mem) (by simp [fixed])
  rw [show T'.loop (φ ⊤) = _ from (hh.map_loop ⊤).symm, ← conj _ (T.loop_mem ⊤), conj_zpow] at eq
  rw [eq_inv_mul_of_mul_eq (mul_left_cancel (mul_right_cancel eq))]
  exact mul_mem (inv_mem hδ) (zpow_mem (T.loop_mem ⊤) k)

/-- **Dehn, Nielsen and Baer.** An isomorphism that keeps the peripheral loops comes from a mapping class. -/
theorem exists_isLift_of_bijOn (hh : IsPeripheralHom T T' h) (injective : ∀ γ ∈ T.deck, h γ = 1 → γ = 1)
    (onto : ∀ γ' ∈ T'.deck, ∃ γ ∈ T.deck, h γ = γ') : ∃ φ, IsLift T T' φ ∧ ∀ γ ∈ T.deck, φ * γ * φ⁻¹ = h γ := by
  -- The inverse is peripheral too, so Kneser's inequality holds in the other direction.
  choose! g mem right using onto
  have left (γ) (hγ : γ ∈ T.deck) : g (h γ) = γ := by
    have quotient := mul_mem (mem _ (hh.mem γ hγ)) (inv_mem hγ)
    refine mul_inv_eq_one.1 (injective _ quotient (mul_right_cancel (b := h γ) ?_))
    rw [← hh.mul _ quotient _ hγ, inv_mul_cancel_right, right _ (hh.mem γ hγ), one_mul]
  refine hh.exists_isLift (of_orbits (h := g) mem (fun γ hγ δ hδ => ?_) fun x => ?_).size_le
  · rw [← left _ (mul_mem (mem γ hγ) (mem δ hδ)), hh.mul _ (mem γ hγ) _ (mem δ hδ), right γ hγ, right δ hδ]
  · obtain ⟨s, hs⟩ := T.exists_isTransversal
    obtain ⟨d, pos, degree⟩ := hh.exists_degree hs
    obtain ⟨p, hp⟩ := card_pos.1 (pos.trans_eq (degree x).symm)
    obtain ⟨γ, hγ, eq⟩ := T'.puncture_eq_iff.1 (mem_filter.1 hp).2.symm
    exact ⟨γ, hγ, p, by rw [eq, ← hh.map_loop, left _ (T.loop_mem p)]⟩

end IsPeripheralHom

/-- The theorem of Dehn, Nielsen and Baer for a bundled isomorphism. -/
theorem exists_isLift_of_mulEquiv (h : T.deck ≃* T'.deck)
    (loop : ∀ (γ : T.deck) p, γ.1 = T.loop p → ∃ p', (h γ).1 = T'.loop p') :
    ∃ φ, IsLift T T' φ ∧ ∀ γ : T.deck, φ * γ.1 * φ⁻¹ = (h γ).1 := by
  classical
  obtain ⟨g, eq⟩ : ∃ g : Perm Cusp → Perm Cusp, ∀ γ hγ, g γ = (h ⟨γ, hγ⟩).1 :=
    ⟨fun γ => if hγ : γ ∈ T.deck then (h ⟨γ, hγ⟩).1 else 1, fun _ hγ => dite_eq_left hγ⟩
  have hg : IsPeripheralHom T T' g := ⟨fun γ hγ => eq γ hγ ▸ (h _).2, fun γ hγ δ hδ => by
    rw [eq γ hγ, eq δ hδ, eq _ (mul_mem hγ hδ)]
    exact congrArg Subtype.val (map_mul h ⟨γ, hγ⟩ ⟨δ, hδ⟩), fun p => eq _ (T.loop_mem p) ▸ loop _ p rfl⟩
  obtain ⟨φ, lift, conj⟩ := hg.exists_isLift_of_bijOn
    (fun γ hγ one => by simpa [eq γ hγ] using one)
    fun γ hγ => ⟨_, (h.symm ⟨γ, hγ⟩).2, (eq _ _).trans (congrArg Subtype.val (h.apply_symm_apply _))⟩
  exact ⟨φ, lift, fun γ => (conj _ γ.2).trans (eq _ γ.2)⟩

/-- An equivariant bijection of the cusps that keeps the directions of the peripheral loops keeps the cyclic order. -/
theorem IsLift.of_loop (conj : ∀ γ, φ * γ * φ⁻¹ ∈ T'.deck ↔ γ ∈ T.deck)
    (loop : ∀ p, φ * T.loop p * φ⁻¹ = T'.loop (φ p)) : IsLift T T' φ := by
  have hh : IsPeripheralHom T T' fun γ => φ * γ * φ⁻¹ :=
    ⟨fun γ => (conj γ).2, by simp [mul_assoc], fun p => ⟨_, loop p⟩⟩
  obtain ⟨ψ, lift, eq⟩ := hh.exists_isLift_of_bijOn (fun γ _ one => by simpa using mul_inv_eq_one.1 one)
    fun γ hγ => ⟨φ⁻¹ * γ * φ, (conj _).1 (by simpa [mul_assoc] using hγ), by simp [mul_assoc]⟩
  exact T.eq_of_conj_eq eq ▸ lift

theorem IsLift.isPeripheralHom (h : IsLift T T' φ) : IsPeripheralHom T T' fun γ => φ * γ * φ⁻¹ :=
  ⟨fun _ => h.conj_mem, by simp [mul_assoc], fun p => ⟨_, (h.loop_apply p).symm⟩⟩

/-- All triangulations of a surface have the same number of edges. -/
theorem IsLift.size_eq (h : IsLift T T' φ) : T.size = T'.size :=
  h.inv.isPeripheralHom.size_le.antisymm h.isPeripheralHom.size_le

/-- The genus does not depend on the triangulation. -/
theorem IsLift.genus_eq (h : IsLift T T' φ) : T.genus = T'.genus := by
  rw [Triangulation.genus, Triangulation.genus, h.size_eq, h.vertices_eq]

end MappingClasses
