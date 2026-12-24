import MappingClasses.Closed.Realization.Descent.Quotient
import MappingClasses.Closed.Realization.Descent.Folding

/-!
# The class of the quotient is unique

This is the uniqueness half of the theorem of Birman and Hilden. Let a lift on the punctured quotient `Q` describe the
identity of the closed surface. It fixes the cone point under the puncture, since a rotation has only one centre. So it
gives a class of the punctured surface, which is trivial because such a class is determined by its action on the closed
surface's circle. By `Folding` the class of `Q` has finite order, and as it does not turn about that cone point, it is
trivial.
-/

noncomputable section

namespace MappingClasses

namespace Orbifold.Descent

open Equiv Triangulation Branched

variable {T : Triangulation} [T.IsClosed] {g Φ : Perm Cusp} {p : ℕ}

namespace Quotient

variable (O : Quotient T g p)

/-- A loop of `Q`, as a lift on the punctured surface. -/
private def toCusps : O.Q.deck →* Perm Cusp := (T.overgroup g).subtype.comp O.η

private theorem toCusps_apply (γ : O.Q.deck) : O.toCusps γ = (O.η γ).1 := rfl

/-- A homomorphism passes to the punctured orbifold if it gives the cone points order `p`. -/
private theorem exists_factor {H : Type} [Group H] (χ : O.Q.deck →* H)
    (orders : ∀ j ∈ O.σ.holes, j ≠ O.base → χ (around O.Q (O.cusp j)) ^ p = 1) :
    ∃ χ' : T.overgroup g →* H, ∀ γ, χ' (O.η γ) = χ γ :=
  O.std.exists_factor O.presents χ fun j hj => by
    by_cases first : j = O.base
    · rw [first, O.root.orderOf_eq, pow_zero]
    · rw [O.order j hj first, O.std.hole_eq_around hj, orders j hj first]

/-- The class fixes the cone point under the puncture. -/
private theorem exists_fixes (h : Descends O.act Φ 1) :
    ∃ δ : O.Q.deck, O.act δ = 1 ∧ δ.1 (O.cusp O.base) = Φ (O.cusp O.base) := by
  obtain ⟨j, hj, δ, moves, loop⟩ := exists_conj_hole O.std (Φ (O.cusp O.base))
  have conj : O.toClosed δ * O.toClosed (O.S (.x j)) ^ 1 * (O.toClosed δ)⁻¹ =
      O.toClosed (O.S (.x O.base)) ^ 1 := Subtype.ext <| by
    simpa [deckEquiv_around, loop, O.std.hole_eq_around O.base_mem, act_apply] using h.conj (around O.Q (O.cusp O.base))
  obtain ⟨rfl, m, eq⟩ := O.closed.malnormal O.isLift O.closedPeriodic hj O.base_mem
    (fun one => O.prime.not_dvd_one ((O.orderOf_hole hj).symm.dvd.trans (orderOf_dvd_of_pow_eq_one one))) conj
  replace eq : O.toClosed δ = O.toClosed (O.S (.x O.base)) ^ m := eq
  refine ⟨δ * O.S (.x O.base) ^ (-m), by simp [act_apply, eq], .trans ?_ moves⟩
  rw [Subgroup.coe_mul, Subgroup.coe_zpow, O.std.loop _ hj, Perm.mul_apply, zpow_loop_apply_self]

/-- Seen from that cone point, the class acts on the punctured surface as a loop around the puncture. -/
private theorem exists_descends_loop (h : Descends O.act Φ 1) (fixed : Φ (O.cusp O.base) = O.cusp O.base) :
    ∃ k : ℤ, Descends O.toCusps Φ (T.loop O.centre ^ k) := by
  -- The class permutes the other cone points, so it acts on the group of the punctured orbifold.
  obtain ⟨α, hα⟩ := O.exists_factor (O.η.comp h.isLift.deckEquiv.toMonoidHom) fun j hj ne => by
    obtain ⟨k, hk, δ, moves, loop⟩ := exists_conj_hole O.std (Φ (O.cusp j))
    have order := O.order k hk fun first => ne <| (O.std.existsUnique (O.cusp O.base)).unique
      ⟨hj, h.isLift.puncture_eq_iff.1 (by rw [fixed, ← moves, first, puncture_deck_apply δ.2])⟩ ⟨O.base_mem, rfl⟩
    simp [deckEquiv_around, loop, conj_pow, orderOf_dvd_iff_pow_eq_one.1 order.dvd]
  replace hα (γ : O.Q.deck) : α (O.η γ) = O.η (h.isLift.deckEquiv γ) := hα γ
  have trivial (κ : T.overgroup g) : T.filled (α κ).1 = T.filled κ.1 := by
    obtain ⟨γ, rfl⟩ := O.presents.surjective κ
    exact hα γ ▸ (by simpa using h.conj γ : O.act (h.isLift.deckEquiv γ) = O.act γ)
  -- On the deck group it is a lift `φ`, which fixes the centre.
  let up : T.deck →* T.overgroup g := Subgroup.inclusion deck_le_overgroup
  let χ : T.deck →* T.deck := ((T.overgroup g).subtype.comp (α.comp up)).codRestrict _ fun γ =>
    O.fill_mem_pi_iff.1 ((trivial (up γ)).symm ▸ O.fill_mem_pi_iff.2 γ.2 : T.filled (α (up γ)).1 ∈ T.pi)
  have centre : χ (around T O.centre) = around T O.centre := Subtype.ext <| by
    have eq : up (around T O.centre) = O.η (around O.Q (O.cusp O.base) ^ p) :=
      Subtype.ext (by rw [← O.std.hole_eq_around O.base_mem, map_pow, Subgroup.coe_pow, (O.root_pow O.root).2]; rfl)
    show (α (up _)).1 = (up (around T O.centre)).1
    rw [eq, hα, map_pow (IsLift.deckEquiv _), deckEquiv_around, fixed]
  obtain ⟨φ, hφ, same⟩ := exists_induced χ fun x => by
    obtain ⟨δ, hδ, rfl⟩ := T.exists_deck_apply O.centre x
    exact ⟨(χ ⟨δ, hδ⟩).1 O.centre, by rw [around_apply ⟨δ, hδ⟩, around_apply, map_mul, map_mul, map_inv, centre]⟩
  have conj {κ : T.overgroup g} (mem : κ.1 ∈ T.deck) : φ * κ.1 * φ⁻¹ = (α κ).1 := congrArg Subtype.val (same ⟨_, mem⟩)
  have stays : φ O.centre = O.centre :=
    T.loop_injective (congrArg Subtype.val ((deckEquiv_around hφ _).symm.trans ((same _).trans centre)))
  -- It acts trivially on the circle of the closed surface, so it is a deck transformation.
  have one : T.filled φ = 1 := Equiv.ext fun x => Circle.push_injective <| by
    obtain ⟨γ, hγ, eq⟩ := mem_pi_iff.1 x.push_mem_pi
    rw [Circle.push_apply (filled_mem_mod hφ), Perm.one_apply, ← eq, ← push_conj hφ hγ,
      ← filled_of_mem (hφ.conj_mem hγ), conj (κ := ⟨γ, deck_le_overgroup hγ⟩) hγ, trivial, filled_of_mem hγ]
  obtain ⟨k, eq⟩ := exists_eq_zpow_loop
    ((act_eq_one_iff hφ).1 (by simpa [one, stays] using (filled_mul_push_position hφ O.centre).symm)) stays
  refine ⟨k, h.isLift, fun γ => T.eq_of_conj_eq fun δ hδ => ?_⟩
  have mem := hφ.inv_conj_mem hδ
  have inner := conj (κ := ⟨_, deck_le_overgroup mem⟩) mem
  have outer := conj (κ := O.η γ * ⟨_, deck_le_overgroup mem⟩ * (O.η γ)⁻¹)
    ((isLift_of_mem_overgroup O.isLift (O.η γ).2).conj_mem mem)
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, ← inner, hα] at outer
  simpa [toCusps_apply, ← eq, mul_assoc] using outer.symm

/-- A lift that is trivial on the punctured surface, and fixes a cusp over its puncture, is trivial. -/
private theorem eq_one (h : Descends O.toCusps Φ 1) (fixed : Φ (O.cusp O.base) = O.cusp O.base) : Φ = 1 := by
  obtain ⟨W, _, χ, orders, periodic⟩ := exists_hom_isPeriodic O.Q O.prime.two_le
  obtain ⟨χ', eq⟩ := O.exists_factor χ fun j hj ne =>
    have ⟨y, e, lies, folded⟩ := O.folded j hj ne
    orders _ y e lies folded
  obtain ⟨n, pos, mem⟩ := periodic Φ h.isLift fun γ => by
    rw [← eq, ← eq]
    exact congrArg χ' (Subtype.ext (by simpa [toCusps_apply] using h.conj γ))
  obtain ⟨k, loop⟩ := exists_eq_zpow_around (γ := ⟨_, mem⟩) (Perm.pow_apply_eq_self_of_apply_eq_self fixed n)
  have one : O.η ⟨_, mem⟩ = 1 := Subtype.ext <| T.eq_of_conj_eq fun δ hδ => by
    obtain ⟨γ, eq⟩ := O.presents.surjective ⟨δ, deck_le_overgroup hδ⟩
    simpa [toCusps_apply, eq] using ((Descends.of_deck O.toCusps ⟨_, mem⟩).conj γ).symm.trans ((h.pow n).conj γ)
  rw [loop, map_zpow, ← O.std.hole_eq_around O.base_mem, ← orderOf_dvd_iff_zpow_eq_one, O.root.orderOf_eq] at one
  obtain rfl : k = 0 := by simpa using one
  exact h.isLift.preservesOrder.eq_one_of_apply_eq pos (by simpa using congrArg Subtype.val loop) fixed

/-- A lift on `Q` that describes the identity of the closed surface is a deck transformation. -/
theorem mem_deck_of_descends (h : Descends O.act Φ 1) : Φ ∈ O.Q.deck := by
  obtain ⟨δ, one, moves⟩ := O.exists_fixes h
  have fixed : (δ.1⁻¹ * Φ) (O.cusp O.base) = O.cusp O.base := Perm.inv_eq_iff_eq.2 moves.symm
  obtain ⟨k, turns⟩ := O.exists_descends_loop (by simpa [one] using (Descends.of_deck O.act δ).inv.mul h) fixed
  let γ := (O.S (.x O.base) ^ p) ^ (-k)
  have back : O.toCusps γ = T.loop O.centre ^ (-k) := by rw [map_zpow, map_pow, toCusps_apply, (O.root_pow O.root).2]
  have eq := O.eq_one (Φ := γ.1 * (δ.1⁻¹ * Φ)) (by simpa [back] using (Descends.of_deck O.toCusps γ).mul turns) <| by
    rw [Perm.mul_apply, fixed, Subgroup.coe_zpow, Subgroup.coe_pow, O.std.loop _ O.base_mem, ← zpow_natCast, ← zpow_mul,
      zpow_loop_apply_self]
  exact (mul_mem_cancel_left (inv_mem δ.2)).1 ((mul_mem_cancel_left γ.2).1 (eq ▸ one_mem _))

end Quotient

end Orbifold.Descent

end MappingClasses
