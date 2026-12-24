import MappingClasses.Curves.Finite
import MappingClasses.Cover.Norm

/-!
# The length of a curve

The paper measures a curve by its weight. We use instead the weight of an arc that follows the curve for two periods.
(An arc that follows it for one may weigh less than the curve.) Then the bounds for arcs apply to curves, and bound
their normal coordinates.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- Some chord that spans two periods of `γ` has weight less than `2 ^ H`. -/
def LengthBits (γ : Perm Cusp) (H : ℕ) : Prop := ∃ x, weight (γ⁻¹ x) (γ x) < 2 ^ H

variable {T : Triangulation} {β γ φ : Perm Cusp} {C R : Set (Perm Cusp)} {H K : ℕ} {x y : Cusp}

namespace LengthBits

theorem mono (h : LengthBits γ H) (le : H ≤ K) : LengthBits γ K :=
  h.imp fun _ lt => lt.trans_le (Nat.pow_le_pow_right (by omega) le)

theorem inv (h : LengthBits γ H) : LengthBits γ⁻¹ H := h.imp fun x lt => by rwa [inv_inv, weight_comm]

/-- A symmetry that moves some edge by a short distance is short. -/
theorem of_edgeDist (mem : γ ∈ modular) (edge : Farey x y) (near : edgeDist (x, y) (γ x, γ y) < 2 ^ H) :
    LengthBits γ (H + 1) := by
  have edge' := edge.map mem
  have le := (weight_le_edgeDist (E := (x, y)) (F := (γ (γ x), γ (γ y))) edge (edge'.map mem)).trans
    (edgeDist_triangle (F := (γ x, γ y)) edge edge' (edge'.map mem))
  rw [modular.edgeDist_apply mem (x, y) (γ x, γ y)] at le
  exact ⟨γ x, by simpa using le.trans_lt (show _ < 2 ^ (H + 1) by omega)⟩

/-- A class multiplies lengths by at most about its norm. -/
theorem conj (h : LengthBits γ H) (norm : NormBits φ K) (order : PreservesOrder φ) :
    LengthBits (φ * γ * φ⁻¹) (H + (K + 2)) :=
  h.elim fun x lt => ⟨φ x, by
    simpa [← pow_add] using (norm.weight_lt order (γ⁻¹ x) (γ x)).trans_le (Nat.mul_le_mul_right _ lt)⟩

theorem of_sameCurve (h : LengthBits γ H) (same : T.SameCurve γ β) : LengthBits β H := by
  obtain ⟨δ, hδ, rfl⟩ := same
  exact h.elim fun x lt => ⟨δ x, by simpa [modular.weight_apply (T.deck_le_modular hδ)] using lt⟩

theorem of_mem_saturate (h : ∀ γ ∈ C, LengthBits γ H) (mem : β ∈ T.saturate C) : LengthBits β H :=
  mem.elim fun γ ⟨hγ, same⟩ => same.elim (h γ hγ).of_sameCurve (h γ hγ).inv.of_sameCurve

/-- A short closed geodesic crosses each edge a small number of times. -/
theorem ncard_separates_le (h : LengthBits γ H) (mem : γ ∈ T.deck) (axis : IsHyperbolic γ) (edge : Farey x y) :
    {β | T.SameCurve γ β ∧ Separates β x y}.ncard ≤ 2 ^ (H + 1) := by
  obtain ⟨b, lt⟩ := h
  have finite := T.finite_crossers (γ⁻¹ b, γ b) (x, y)
  calc {β | T.SameCurve γ β ∧ Separates β x y}.ncard
    _ ≤ ((fun δ => δ⁻¹ * γ * δ) '' T.crossers (γ⁻¹ b, γ b) (x, y)).ncard :=
        Set.ncard_le_ncard (fun _ h => by exact h.1.exists_crosser mem axis h.2 b) (finite.image _)
    _ ≤ T.arcInter (γ⁻¹ b, γ b) (x, y) := Set.ncard_image_le finite
    _ = T.crossings (γ⁻¹ b) (γ b) (T.under x y) := (T.crossings_eq_arcInter (T.over_under edge) ..).symm
    _ ≤ ∑ e, T.crossings (γ⁻¹ b) (γ b) e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ 2 ^ (H + 1) := by rw [T.sum_crossings]; omega

end LengthBits

/-- A system of short curves crosses each edge a small number of times. -/
theorem Triangulation.IsCurveSystem.ncard_between_le (hR : T.IsCurveSystem R) (short : ∀ γ ∈ R, LengthBits γ H)
    (edge : Farey x y) : {γ ∈ R | x ∈ leftOf γ ∧ y ∉ leftOf γ}.ncard ≤ 2 ^ (H + 1) * T.size := by
  classical
  obtain ⟨label, spec⟩ := hR.exists_label
  obtain ⟨s, eq⟩ := (hR.finite_between x y).exists_finset_coe
  have mem {γ} (h : γ ∈ s) : γ ∈ R ∧ x ∈ leftOf γ ∧ y ∉ leftOf γ := (Set.ext_iff.1 eq γ).1 h
  rw [← eq, Set.ncard_coe_finset]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := label) (fun _ _ => Finset.mem_univ _) (2 ^ (H + 1))
    fun e _ => ?_).trans (by simp)
  obtain empty | ⟨γ, fibre⟩ := (s.filter (label · = e)).eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨hγ, rfl⟩ := Finset.mem_filter.1 fibre
  have curve := hR.isCurve γ (mem hγ).1
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (fun β hβ => ?_) (T.finite_separates curve.mem curve.isHyperbolic x y)).trans
    ((short γ (mem hγ).1).ncard_separates_le curve.mem curve.isHyperbolic edge)
  obtain ⟨hβ, same⟩ := Finset.mem_filter.1 hβ
  exact ⟨(spec γ (mem hγ).1 β (mem hβ).1).1 same.symm, fun sides => (mem hβ).2.2 (sides.1 (mem hβ).2.1)⟩

/-- So it has small normal coordinates. -/
theorem Triangulation.IsCurveSystem.systemCode_le (hR : T.IsCurveSystem R) (short : ∀ γ ∈ R, LengthBits γ H) :
    ∀ n ∈ T.systemCode R, n.val ≤ 2 ^ (H + 1) * T.size := fun _ mem => by
  obtain ⟨e, rfl⟩ := List.mem_ofFn.1 mem
  exact hR.ncard_between_le short (T.over_liftEdge e).farey

end MappingClasses
