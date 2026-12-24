import MappingClasses.Returns.Defs
import MappingClasses.Cover.Lifts

/-!
# First facts about crossings

The crossing `u` of `r` with `s` is seen from the start of `s` as the crossing `u⁻¹` of `s` with `r`. We show that a
crossing survives when the two arcs are turned a little about `p`, that it is determined by its arc, and that the
crossings are linearly ordered along `r`. Most arguments consist of looking at a picture of a few chords from several of
its cusps.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T T' : Triangulation} {p r r' s s' : Cusp} {u v w φ : Perm Cusp}

theorem Triangulation.mem_meets : u ∈ T.meets p r s ↔ u ∈ T.deck ∧ Linked p r (u p) (u s) := .rfl

theorem finite_meets (T : Triangulation) (p r s : Cusp) : (T.meets p r s).Finite := T.finite_crossers (p, r) (p, s)

/-- Exchanging the two arcs reverses the arc of a crossing. -/
theorem inv_mem_meets : u⁻¹ ∈ T.meets p s r ↔ u ∈ T.meets p r s := by
  rw [mem_meets, mem_meets, inv_mem_iff]
  refine and_congr_right fun hu => ?_
  rw [← (preservesOrder_of_mem hu).linked_iff, linked_comm]
  simp

/-- The arc from `p` to `u⁻¹ p` is the reverse of the arc from `p` to `u p`. -/
theorem Triangulation.IsArc.inv (h : T.IsArc (p, u p)) (hu : u ∈ T.deck) : T.IsArc (p, u⁻¹ p) :=
  h.swap.congr ⟨u⁻¹, inv_mem hu, by simp, rfl⟩

theorem Triangulation.Apart.inv_left {a : Chord} (h : T.Apart (p, u p) a) (hu : u ∈ T.deck) : T.Apart (p, u⁻¹ p) a :=
  h.swap_left.congr ⟨u⁻¹, inv_mem hu, by simp, rfl⟩ (.refl a)

theorem inv_mem_returns (h : u ∈ T.returns p r s) : u⁻¹ ∈ T.returns p s r := ⟨inv_mem_meets.2 h.1, h.2.inv h.1.1⟩

/-! ## The two directions of a crossing -/

/-- The same crossing, seen from the start of `s`. -/
theorem rises_iff (hu : u ∈ T.deck) : Rises p r s u ↔ Ccw p (u⁻¹ r) s ∧ Ccw p s (u⁻¹ p) := by
  have turn := @(preservesOrder_of_mem hu).ccw_iff
  rw [← @turn p (u⁻¹ r), ← @turn p s]
  simp only [Perm.coe_inv, apply_symm_apply]
  by_picture []

/-- If `s` comes from the later side of `r`, then `r` comes from the earlier side of `s`. -/
theorem rises_inv_iff (h : u ∈ T.meets p r s) : Rises p s r u⁻¹ ↔ ¬ Rises p r s u := by
  rw [rises_iff (inv_mem h.1), inv_inv]
  by_picture [h.2]

theorem rises_or_rises (h : u ∈ T.meets p r s) : Rises p r s u ∨ Rises p s r u⁻¹ :=
  or_iff_not_imp_left.2 (rises_inv_iff h).2

theorem Rises.mem (h : Rises p r s u) (hu : u ∈ T.deck) : u ∈ T.meets p r s := ⟨hu, by by_picture [h]⟩

/-- A crossing persists while `r` turns towards `u p` and `s` turns towards `u⁻¹ p`. -/
theorem Rises.mono (h : Rises p r s u) (hu : u ∈ T.deck) (h₁ : Ccw p (u p) r') (h₂ : ¬ Ccw p r r') (h₃ : ¬ Ccw p s' s)
    (h₄ : Ccw p s' (u⁻¹ p)) : Rises p r' s' u := by
  rw [← (preservesOrder_of_mem hu).ccw_iff] at h₃ h₄
  simp only [Perm.coe_inv, apply_symm_apply] at h₄
  by_picture [h, h₁, h₂, h₃, h₄]

/-- The reversed arc of `u` follows `s` and then runs beside `r`, so `r` can cross it only where `r` crosses `s`. -/
theorem meets_inv_subset (hr : T.IsArc (p, r)) (hu : u ∈ T.meets p r s) : T.meets p r (u⁻¹ p) ⊆ T.meets p r s := by
  intro v hv
  rw [← inv_mem_meets] at hu hv ⊢
  have : ¬ Linked (u⁻¹ p) (u⁻¹ r) (v⁻¹ p) (v⁻¹ r) :=
    (hr.apart.congr (sameArc_smul hu.1 _) (sameArc_smul hv.1 _)).not_linked
  exact ⟨hv.1, by by_picture [hu.2, hv.2, this]⟩

theorem notMem_meets_inv : u ∉ T.meets p r (u⁻¹ p) := fun h => by
  have : Linked p r (u p) p := by simpa using h.2
  by_picture [this]

/-- Replacing `s` by the reversed arc of a crossing lowers the number of crossings with `r`. -/
theorem ncard_meets_inv_lt (hr : T.IsArc (p, r)) (hu : u ∈ T.meets p r s) :
    (T.meets p r (u⁻¹ p)).ncard < (T.meets p r s).ncard :=
  Set.ncard_lt_ncard ⟨meets_inv_subset hr hu, fun h => notMem_meets_inv (h hu)⟩ (finite_meets T p r s)

/-- A crossing is determined by the arc that it gives, because a simple arc cannot make a full turn about a cusp. -/
theorem eq_of_mem_meets (hr : T.IsArc (p, r)) (hu : u ∈ T.meets p r s) (hv : v ∈ T.meets p r s) (h : u p = v p) :
    u = v := by
  obtain ⟨k, hk⟩ := exists_eq_zpow_loop (mul_mem hv.1 (inv_mem hu.1)) (p := u p) (by simp [← h])
  obtain rfl := mul_inv_eq_iff_eq_mul.1 hk
  have cross := hu.2
  have cross' := hv.2
  simp only [Perm.mul_apply, zpow_loop_apply_self] at cross'
  have simple : ¬ Linked p r ((T.loop (u p) ^ k) p) ((T.loop (u p) ^ k) r) := hr.apart _ (zpow_mem (T.loop_mem _) k)
  have hp : p ≠ u p := by by_picture [cross]
  have hr : r ≠ u p := by by_picture [cross]
  have moved := (preservesOrder_of_mem (zpow_mem (T.loop_mem (u p)) k)).linked cross
  rw [zpow_loop_apply_self] at moved
  obtain lt | rfl | lt := lt_trichotomy k 0
  · have back {x} (hx : x ≠ u p) : Ccw (u p) ((T.loop (u p) ^ k) x) x := (ccw_zpow_loop_iff (j := 0) hx).2 lt
    exfalso
    by_picture [cross', back hp, back hr, moved, simple]
  · simp
  · have on {x} (hx : x ≠ u p) : Ccw (u p) x ((T.loop (u p) ^ k) x) := (ccw_zpow_loop_iff (i := 0) hx).2 lt
    exfalso
    by_picture [cross', on hp, on hr, moved, simple]

/-- Let two crossings rise, and let the later one on `r` be a return. Then it is the earlier one on `s`. -/
theorem Rises.ccw_inv (hu : Rises p r s u) (hv : Rises p r s v) (du : u ∈ T.deck) (dv : v ∈ T.deck)
    (hs : T.IsArc (p, s)) (simple : T.IsArc (p, v p)) (h : Ccw p (u p) (v p)) : Ccw p (u⁻¹ p) (v⁻¹ p) := by
  have late := ((rises_iff dv).1 hv).2
  obtain k | k | k := ccw_trichotomy ((rises_iff du).1 hu).2.ne₁₃.symm late.ne₁₃.symm
  · exact k
  · obtain rfl := inv_injective (eq_of_mem_meets hs (inv_mem_meets.2 (hu.mem du)) (inv_mem_meets.2 (hv.mem dv)) k)
    exact absurd rfl h.ne₂₃
  · exact absurd ((hu.mono du h hv.1.asymm late.asymm k).mem du).2 ((simple.apart.inv_left dv).symm u du)

/-! ## The order of the crossings -/

theorem Before.refl : Before p s u u := Shields.refl

theorem Before.trans (h : Before p s u v) (h' : Before p s v w) : Before p s u w := Shields.trans h h'

theorem Before.antisymm (h : Before p s u v) (h' : Before p s v u) (hu : u ∈ T.meets p r s) (hv : v ∈ T.deck) : u = v :=
  eq_of_shields hu.1 hv (fun e => hu.2.ne_right (congrArg u e)) h h'

/-- An arc that makes a crossing makes all earlier ones too. -/
theorem Before.mem_meets (h : Before p s u v) (hu : u ∈ T.deck) (hv : v ∈ T.meets p r s) : u ∈ T.meets p r s :=
  ⟨hu, Shields.linked h hv.2⟩

theorem before_total (hs : T.IsArc (p, s)) (hu : u ∈ T.meets p r s) (hv : v ∈ T.meets p r s) :
    Before p s u v ∨ Before p s v u :=
  shields_total hu.2 hv.2 (hs.apart.congr (sameArc_smul hu.1 _) (sameArc_smul hv.1 _)).not_linked

/-! ## Homeomorphisms -/

theorem IsLift.conj_mem_meets (hφ : IsLift T T' φ) :
    φ * u * φ⁻¹ ∈ T'.meets (φ p) (φ r) (φ s) ↔ u ∈ T.meets p r s := by
  simp [mem_meets, hφ.conj_mem_iff, hφ.linked_iff]

theorem IsLift.conj_mem_returns (hφ : IsLift T T' φ) :
    φ * u * φ⁻¹ ∈ T'.returns (φ p) (φ r) (φ s) ↔ u ∈ T.returns p r s :=
  and_congr hφ.conj_mem_meets (by simpa using isArc_smul_iff hφ (a := (p, u p)))

theorem IsLift.rises_conj (hφ : IsLift T T' φ) : Rises (φ p) (φ r) (φ s) (φ * u * φ⁻¹) ↔ Rises p r s u := by
  simp [Rises, hφ.ccw_iff]

theorem IsLift.before_conj (hφ : IsLift T T' φ) : Before (φ p) (φ s) (φ * u * φ⁻¹) (φ * v * φ⁻¹) ↔ Before p s u v := by
  simp [Before, hφ.preservesOrder.shields_iff]

end MappingClasses
