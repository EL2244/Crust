import MappingClasses.Cover.Recognition
import MappingClasses.Closed.Periodic.Branched.HalfTwists

/-!
# Mirror images

A presentation does not tell which way an orbifold is oriented, so we may have to pass to the mirror image of a surface.
Its deck group is the conjugate of the given one by the reflection `x ↦ -x` of the Farey tessellation.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Branched

namespace Orbifold

variable {r : Perm Cusp} {ε : ℤ} {U U' : Triangulation} {x y : Cusp}

/-- `r` is a lift of a homeomorphism from `U'` to `U`, which multiplies the orientation by `ε`. -/
structure IsSignedLift (r : Perm Cusp) (ε : ℤ) (U' U : Triangulation) : Prop where
  mem_iff : ∀ γ, r * γ * r⁻¹ ∈ U.deck ↔ γ ∈ U'.deck
  loop : ∀ p, r * U'.loop p * r⁻¹ = U.loop (r p) ^ ε

namespace IsSignedLift

/-- The isomorphism of the deck groups. -/
def equiv (h : IsSignedLift r ε U' U) : U'.deck ≃* U.deck where
  __ := (MulAut.conj r).subtypeEquiv fun γ => (h.mem_iff γ).symm
  map_mul' _ _ := Subtype.ext conj_mul.symm

theorem equiv_apply (h : IsSignedLift r ε U' U) (γ : U'.deck) (x : Cusp) : (h.equiv γ).1 (r x) = r (γ.1 x) :=
  congrArg (r <| γ.1 ·) (r.symm_apply_apply x)

theorem equiv_around (h : IsSignedLift r ε U' U) (p : Cusp) : h.equiv (around U' p) = around U (r p) ^ ε :=
  Subtype.ext (h.loop p)

theorem puncture_eq_iff (h : IsSignedLift r ε U' U) :
    U.puncture (r x) = U.puncture (r y) ↔ U'.puncture x = U'.puncture y := by
  simp only [Triangulation.puncture_eq_iff]
  exact ⟨fun ⟨γ, hγ, eq⟩ => ⟨r⁻¹ * γ * r, (h.equiv.symm ⟨γ, hγ⟩).2, by simp [eq]⟩,
    fun ⟨γ, hγ, eq⟩ => ⟨_, (h.mem_iff γ).2 hγ, by simp [eq]⟩⟩

end IsSignedLift

open WithTop.LinearOrderedAddCommGroup (coe_neg neg_top) in
/-- The reflection preserves the tessellation and reverses the cyclic order. -/
private theorem exists_reflection : ∃ r : Perm Cusp, (∀ x, r (r x) = x) ∧ (∀ x y, Farey x y → Farey (r x) (r y)) ∧
    ∀ x y z, Ccw x y z → Ccw (r x) (r z) (r y) := by
  refine ⟨.neg Cusp, neg_neg, fun x y edge => .trans ?_ edge, fun x y z => ?_⟩
  · cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;>
      simp only [Equiv.neg_apply, neg_top, ← coe_neg] <;>
      simp [Cusp.num, Cusp.den, neg_add_eq_sub, abs_sub_comm, -coe_neg]
  · cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;> cases z using WithTop.recTopCoe <;>
      simp only [Equiv.neg_apply, neg_top, ← coe_neg, ccw_def, WithTop.coe_lt_coe, neg_lt_neg_iff, WithTop.coe_lt_top,
        not_top_lt] <;> tauto

/-- Every surface has a mirror image. One reflection serves for all surfaces. -/
theorem exists_mirror : ∃ r : Perm Cusp, r⁻¹ = r ∧ (∀ x y z, Ccw x y z → Ccw (r x) (r z) (r y)) ∧
    ∀ U, ∃ U', IsSignedLift r (-1) U' U := by
  obtain ⟨r, twice, edges, reverses⟩ := exists_reflection
  have inv : r⁻¹ = r := inv_eq_of_mul_eq_one_left (Equiv.ext twice)
  have conj (γ : Perm Cusp) (x) : (r * γ * r⁻¹) x = r (γ (r x)) := by rw [inv]; rfl
  have back (γ : Perm Cusp) : r * (r * γ * r⁻¹) * r⁻¹ = γ := Equiv.ext fun x => by simp only [conj, twice]
  refine ⟨r, inv, reverses, fun U => ?_⟩
  obtain ⟨G, mem⟩ : ∃ G : Subgroup (Perm Cusp), ∀ γ, r * γ * r⁻¹ ∈ U.deck ↔ γ ∈ G :=
    ⟨U.deck.comap (MulAut.conj r).toMonoidHom, fun _ => .rfl⟩
  have mirrored {γ} (hγ : γ ∈ U.deck) : r * γ * r⁻¹ ∈ G := by rwa [← mem, back]
  obtain ⟨U', rfl⟩ := exists_deck_eq (G := G)
    (fun γ hγ => have h := deck_le_modular ((mem γ).2 hγ); mem_modular
      (fun x y z ccw => by
        simpa only [conj, twice] using reverses _ _ _ (modular.preservesOrder h (reverses _ _ _ ccw)))
      fun x y edge => by simpa only [conj, twice] using edges _ _ ((edges _ _ edge).map h))
    (fun γ hγ one => by simpa using U.eq_one_of_pow_eq_one ((mem γ).2 hγ) (n := 6) (by omega) (by simp [one]))
    ⟨_, Set.finite_range fun e => (r (U.liftEdge e).1, r (U.liftEdge e).2), fun x y edge => by
      obtain ⟨γ, hγ, hx, hy⟩ := (U.over_under (edges x y edge)).exists_deck (U.over_liftEdge _)
      exact ⟨_, mirrored hγ, _, by rw [conj, conj, hx, hy]⟩⟩
  refine ⟨U', mem, fun p => ?_⟩
  have fixed := U.zpow_loop_apply_self (r p) (-1)
  suffices U'.IsLoop p (r * U.loop (r p) ^ (-1 : ℤ) * r⁻¹) by rw [this.loop_eq, back]
  refine ⟨mirrored (zpow_mem (U.loop_mem _) _), by rw [conj, fixed, twice], fun x ne => ?_, fun γ hγ stays => ?_⟩
  · simpa only [conj, twice, zpow_zero, Perm.one_apply] using
      reverses _ _ _ ((U.ccw_zpow_loop_iff (i := -1) (j := 0) (r.injective.ne ne)).2 (by omega))
  · obtain ⟨k, eq⟩ := exists_eq_zpow_loop ((mem γ).2 hγ) (p := r p) (by rw [conj, twice, stays])
    exact ⟨-k, by rw [conj_zpow, ← zpow_mul, neg_one_mul, neg_neg, ← eq, back]⟩

/-- Every surface has a copy with the sign `ε`. One permutation, the identity or the reflection, serves for all
surfaces. -/
theorem exists_isSignedLift (sign : ε = 1 ∨ ε = -1) : ∃ r, ∀ U, ∃ U', IsSignedLift r ε U' U := by
  obtain rfl | rfl := sign
  exacts [⟨1, fun U => ⟨U, by simp, by simp⟩⟩, exists_mirror.imp fun _ h => h.2.2]

end Orbifold

end MappingClasses
