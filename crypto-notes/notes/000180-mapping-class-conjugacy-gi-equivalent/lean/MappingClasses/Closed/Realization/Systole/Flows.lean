import MappingClasses.Closed.Singular.Thurston.Limits

/-!
# Translations of a compact circle

A hyperbolic isometry fixes the two ends of its axis, and moves every other point of the circle from the one towards the
other. We take this as the definition of a *translation*. We show that its orbits converge, and that its roots are
translations too.
-/

noncomputable section

namespace MappingClasses

open Equiv Filter

namespace Systole

open Singular

variable {β : Type} [LinearOrder β] {φ : Perm β} {c p q u v z : β} {n : ℕ}

/-- `φ` translates along the geodesic from `u` to `v`. -/
structure Flows (φ : Perm β) (u v : β) : Prop where
  order : PreservesOrder φ
  ne : u ≠ v
  source : φ u = u
  sink : φ v = v
  /-- The image of `z` lies between `z` and `v`. -/
  moves : ∀ z, z ≠ u → z ≠ v → Linked v z u (φ z)

/-- It is enough that each point moves forwards under some power. -/
theorem Flows.of_exists_pow (order : PreservesOrder φ) (ne : u ≠ v) (source : φ u = u) (sink : φ v = v)
    (moves : ∀ z, z ≠ u → z ≠ v → ∃ n : ℕ, Linked v z u ((φ ^ n) z)) : Flows φ u v := by
  refine ⟨order, ne, source, sink, fun z hu hv => by_contra fun back => (moves z hu hv).elim fun n => ?_⟩
  induction n with
  | zero => exact fun (h : Linked v z u z) => by by_picture [h]
  | succ n ih =>
    have keeps (x y : β) : Ccw u (φ x) (φ y) ↔ Ccw u x y := by rw [← order.ccw_iff (y := x), source]
    rw [pow_succ', Perm.mul_apply]
    by_picture [sink ▸ keeps z v, back, sink ▸ keeps ((φ ^ n) z) v, ih, keeps z ((φ ^ n) z), keeps ((φ ^ n) z) z,
      sink ▸ keeps v z, sink ▸ keeps v ((φ ^ n) z)]

namespace Flows

variable (h : Flows φ u v)
include h

theorem eq_or_eq (fixed : φ z = z) : z = u ∨ z = v := by by_picture [fixed, h.moves z]

theorem inv : Flows φ⁻¹ v u := by
  refine ⟨h.order.inv, h.ne.symm, Perm.inv_eq_iff_eq.2 h.sink.symm, Perm.inv_eq_iff_eq.2 h.source.symm,
    fun z hv hu => ?_⟩
  obtain ⟨z, rfl⟩ := φ.surjective z
  rw [show φ⁻¹ (φ z) = z from φ.symm_apply_apply z]
  by_picture [h.moves z (fun eq => hu (eq ▸ h.source)) fun eq => hv (eq ▸ h.sink)]

theorem pow (pos : 0 < n) : Flows (φ ^ n) u v := by
  refine ⟨h.order.pow n, h.ne, Perm.pow_apply_eq_self_of_apply_eq_self h.source n,
    Perm.pow_apply_eq_self_of_apply_eq_self h.sink n, fun z hu hv => ?_⟩
  induction n, pos using Nat.le_induction with
  | base => simpa using h.moves z hu hv
  | succ n _ ih =>
    rw [pow_succ', Perm.mul_apply]
    by_picture [ih, h.moves ((φ ^ n) z)]

theorem zpow_source (k : ℤ) : (φ ^ k) u = u := Perm.zpow_apply_eq_self_of_apply_eq_self h.source k

theorem zpow_sink (k : ℤ) : (φ ^ k) v = v := Perm.zpow_apply_eq_self_of_apply_eq_self h.sink k

end Flows

variable [CompactCircle β]

/-- A root of a translation is a translation along the same axis. -/
theorem Flows.of_pow (h : Flows (φ ^ n) u v) (order : PreservesOrder φ) : Flows φ u v := by
  obtain ⟨z, third⟩ := CompactCircle.dense h.ne
  have comm (x : β) : (φ ^ n) (φ x) = φ ((φ ^ n) x) := by rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply]
  have fixes : φ u = u ∧ φ v = v := by
    by_picture [h.eq_or_eq ((comm u).trans (congrArg φ h.source)), h.eq_or_eq ((comm v).trans (congrArg φ h.sink)),
      order.linked (h.moves z third.ne₁₂.symm third.ne₂₃), comm z ▸ h.moves (φ z)]
  exact .of_exists_pow order h.ne fixes.1 fixes.2 fun z hu hv => ⟨n, h.moves z hu hv⟩

/-- An orbit that keeps its direction and never completes a turn accumulates only at fixed points. -/
theorem apply_eq_of_converges {F : Filter ℕ} [F.NeBot] (order : PreservesOrder φ) (le : F ≤ atTop)
    (limit : Converges F (fun n => (φ ^ n) z) c)
    (steady : ∀ i j : ℕ, 0 < i → i + 1 < j → Linked ((φ ^ i) z) ((φ ^ j) z) ((φ ^ (i + 1)) z) ((φ ^ (j + 1)) z)) :
    φ c = c := by
  by_contra ne
  obtain ⟨a, ha⟩ := CompactCircle.dense ne
  obtain ⟨b, hb⟩ := CompactCircle.dense (Ne.symm ne)
  have near := (limit a b (by by_picture [ha, hb])).and (limit.map order b a (by by_picture [ha, hb]))
  obtain ⟨i, hi, pos⟩ := (near.and (le (eventually_ge_atTop 1))).exists
  obtain ⟨j, hj, lt⟩ := (near.and (le (eventually_ge_atTop (i + 2)))).exists
  have linked := steady i j pos lt
  simp only [pow_succ', Perm.mul_apply] at linked
  by_picture [hi, hj, linked]

/-- Orbits converge to the attracting end of the axis. -/
theorem Flows.converges (h : Flows φ u v) (hu : z ≠ u) (hv : z ≠ v) : Converges atTop (fun n : ℕ => (φ ^ n) z) v := by
  have ahead {n : ℕ} (pos : 0 < n) := (h.pow pos).moves z hu hv
  have later {i j : ℕ} (pos : 0 < i) (lt : i < j) : Linked v ((φ ^ i) z) u ((φ ^ j) z) := by
    rw [← Nat.sub_add_cancel lt.le, pow_add, Perm.mul_apply]
    by_picture [ahead pos, (h.pow (Nat.sub_pos_of_lt lt)).moves ((φ ^ i) z)]
  refine fun a b around => by_contra fun often => ?_
  have := frequently_iff_neBot.1 (not_eventually.1 often)
  obtain ⟨F, le, _, c, limit⟩ := exists_converges (atTop ⊓ 𝓟 {n : ℕ | ¬ Ccw a ((φ ^ n) z) b}) fun n => (φ ^ n) z
  obtain ⟨late, outside⟩ := le_inf_iff.1 le
  obtain rfl | rfl := h.eq_or_eq <| apply_eq_of_converges h.order late limit fun i j pos lt => by
    by_picture [later pos i.lt_succ_self, later i.succ_pos lt, later (Nat.zero_lt_of_lt lt) j.lt_succ_self]
  · obtain side | side : Ccw v c z ∨ Ccw z c v := by by_picture [hu, hv, h.ne]
    all_goals
      obtain ⟨n, near, pos⟩ := ((limit _ _ side).and (late (eventually_ge_atTop 1))).exists
      by_picture [side, near, ahead pos]
  · obtain ⟨n, near, far⟩ := ((limit a b around).and (le_principal_iff.1 outside)).exists
    exact far near

/-- A chord that crosses the axis has a translate that passes between `z` and its image. -/
theorem Flows.exists_passes (h : Flows φ u v) (hu : z ≠ u) (hv : z ≠ v) (front : Ccw p v q) (back : Ccw q u p) :
    ∃ k : ℤ, Ccw ((φ ^ k) p) v ((φ ^ k) q) ∧ Ccw ((φ ^ k) p) (φ z) ((φ ^ k) q) ∧
      ¬ Ccw ((φ ^ k) p) u ((φ ^ k) q) ∧ ¬ Ccw ((φ ^ k) p) z ((φ ^ k) q) := by
  obtain ⟨i, late⟩ := (h.converges hu hv p q front).exists
  obtain ⟨j, early⟩ := (h.inv.converges hv hu q p back).exists
  obtain ⟨k, before, after⟩ : ∃ k : ℤ, ¬ Ccw p ((φ ^ k) z) q ∧ Ccw p ((φ ^ k) (φ z)) q := by
    by_contra none
    have all (n : ℕ) : ¬ Ccw p ((φ ^ (-j + n : ℤ)) z) q := by
      induction n with
      | zero => simpa using show ¬ Ccw p ((φ⁻¹ ^ j) z) q by by_picture [early]
      | succ n ih => exact fun next => none ⟨_, ih, by rwa [Nat.cast_succ, ← add_assoc, zpow_add_one] at next⟩
    exact all (j + i) (by simpa using late)
  have move (x : β) : Ccw ((φ ^ (-k)) p) x ((φ ^ (-k)) q) ↔ Ccw p ((φ ^ k) x) q := by
    simp [← (h.order.zpow k).ccw_iff (y := x)]
  refine ⟨-k, ?_⟩
  simp only [move, h.zpow_source, h.zpow_sink]
  exact ⟨front, after, by by_picture [back], before⟩

end Systole

end MappingClasses
