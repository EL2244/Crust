import MappingClasses.Curves.Axes
import MappingClasses.Compute.Lifts

/-!
# How far along an axis a cusp lies

The translates of an edge across the axis of `γ` cut the plane into strips. A chord crosses all the edges between the
strips of its ends, so its weight bounds their distance, and the strip of a cusp is found by bisection.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The edge `F` crosses the axis of `γ` from left to right. -/
structure EdgeAcross (γ : Perm Cusp) (F : Chord) : Prop where
  isHyperbolic : IsHyperbolic γ
  farey : Farey F.1 F.2
  left : F.1 ∈ leftOf γ
  right : F.2 ∉ leftOf γ

/-- The number of the first translate of `F` that `z` has not passed. -/
def strip (γ : Perm Cusp) (F : Chord) (z : Cusp) : ℤ :=
  let w := weight F.1 z
  bisect (fun n => Ccw (modularPow γ (n - w - 2) F.1) (modularPow γ (n - w - 2) F.2) z) (2 * w + 3) - w - 1

@[ptime] theorem btime_strip {A : Type} {e : A → Tree} {γ : A → Perm Cusp} {F : A → Chord} {z : A → Cusp}
    (hγ : LiftTime e γ) (hF : PTime e F) (hz : PTime e z) : BTime e fun a => strip (γ a) (F a) (z a) := by
  unfold strip
  polytime

namespace EdgeAcross

variable {γ δ : Perm Cusp} {F : Chord} {a b z : Cusp} {i j k : ℤ} (h : EdgeAcross γ F)
include h

private theorem ccw_translates (lt : i < j) :
    Ccw ((γ ^ i) F.1) ((γ ^ i) F.2) ((γ ^ j) F.2) ∧ Ccw ((γ ^ j) F.2) ((γ ^ j) F.1) ((γ ^ i) F.1) :=
  ⟨(h.isHyperbolic.ccw_zpow_right ((h.isHyperbolic.zpow_apply_mem_leftOf i).2 h.left) h.right).2 lt,
    (h.isHyperbolic.ccw_zpow_left h.left (mt (h.isHyperbolic.zpow_apply_mem_leftOf j).1 h.right)).2 lt⟩

private theorem sub_le_weight (behind : ¬ Ccw ((γ ^ i) F.1) ((γ ^ i) F.2) a)
    (ahead : Ccw ((γ ^ j) F.1) ((γ ^ j) F.2) b) : j - i ≤ weight a b := by
  have distinct : Function.Injective fun k : ℤ => ((γ ^ k) F.1, (γ ^ k) F.2) :=
    .of_lt_imp_ne fun _ _ lt => ne_of_apply_ne Prod.snd (h.ccw_translates lt).1.ne₂₃
  rw [← Int.toNat_le, ← Int.card_Ioc, ← Set.ncard_coe_finset, Finset.coe_Ioc, weight_eq_ncard]
  refine Set.ncard_le_ncard_of_injOn _ (fun k ⟨after, before⟩ => ?_) distinct.injOn (finite_edgesCrossed a b)
  refine ⟨h.farey.map (zpow_mem h.isHyperbolic.mem_modular k), ?_, ?_⟩ <;> dsimp only
  · by_picture [h.ccw_translates after, behind]
  · obtain rfl | lt := before.eq_or_lt
    exacts [ahead, by by_picture [h.ccw_translates lt, ahead]]

private theorem ccw_start : Ccw ((γ ^ (-1 : ℤ)) F.1) ((γ ^ (-1 : ℤ)) F.2) F.1 := by
  have := h.ccw_translates (show (-1 : ℤ) < 0 by omega)
  simp only [zpow_zero, Perm.one_apply] at this
  by_picture [this]

/-- The cusp `z` has passed exactly the translates before its strip. -/
theorem lt_strip : k < strip γ F z ↔ Ccw ((γ ^ k) F.1) ((γ ^ k) F.2) z := by
  simp only [strip, modularPow_eq h.isHyperbolic.mem_modular]
  generalize hw : weight F.1 z = w
  obtain ⟨-, ahead, behind⟩ :=
    bisect_spec (p := fun n : ℕ => Ccw ((γ ^ (n - w - 2 : ℤ)) F.1) ((γ ^ (n - w - 2 : ℤ)) F.2) z) (N := 2 * w + 3)
    (by_contra fun behind => by have := h.sub_le_weight behind h.ccw_start; rw [weight_comm] at this; omega)
    fun ahead => by have := h.sub_le_weight (i := 0) (a := F.1) (by simp) ahead; omega
  generalize bisect _ _ = n at ahead behind
  obtain lt | rfl | rfl | lt : k < n - w - 2 ∨ k = n - w - 2 ∨ k = (n + 1 : ℕ) - w - 2 ∨ (n + 1 : ℕ) - w - 2 < k := by
    omega
  · exact iff_of_true (by omega) (by by_picture [h.ccw_translates lt, ahead])
  · exact iff_of_true (by omega) ahead
  · exact iff_of_false (by omega) behind
  · exact iff_of_false (by omega) (by by_picture [h.ccw_translates lt, behind])

theorem strip_start : strip γ F F.1 = 0 := by
  have := h.lt_strip.2 h.ccw_start
  have := mt (h.lt_strip (k := 0) (z := F.1)).1 (by simp)
  omega

/-- A chord passes at most one strip more than it crosses edges. -/
theorem strip_le (a b : Cusp) : strip γ F b ≤ strip γ F a + weight a b + 1 := by
  have := h.sub_le_weight (a := a) (b := b) (mt h.lt_strip.2 (lt_irrefl _)) (h.lt_strip.1 (sub_one_lt _))
  omega

theorem strip_zpow_apply (k : ℤ) (z : Cusp) : strip γ F ((γ ^ k) z) = strip γ F z + k := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← sub_lt_iff_lt_add, h.lt_strip, h.lt_strip, ← (h.isHyperbolic.preservesOrder.zpow k).ccw_iff (z := z)]
  simp only [← Perm.mul_apply, ← zpow_add, add_sub_cancel]

theorem conj (hδ : δ ∈ modular) : EdgeAcross (δ * γ * δ⁻¹) (δ F.1, δ F.2) :=
  ⟨⟨mul_mem (mul_mem hδ h.isHyperbolic.mem_modular) (inv_mem hδ), fun x n pos eq =>
      h.isHyperbolic.pow_apply_ne (δ⁻¹ x) n pos (Perm.eq_inv_iff_eq.2 (by rwa [conj_pow] at eq))⟩,
    h.farey.map hδ, (apply_mem_leftOf_conj (modular.preservesOrder hδ)).2 h.left,
    mt (apply_mem_leftOf_conj (modular.preservesOrder hδ)).1 h.right⟩

theorem strip_conj (hδ : δ ∈ modular) (z : Cusp) : strip (δ * γ * δ⁻¹) (δ F.1, δ F.2) (δ z) = strip γ F z :=
  eq_of_forall_lt_iff fun j => by
    rw [h.lt_strip, (h.conj hδ).lt_strip]
    simp [conj_zpow, (modular.preservesOrder hδ).ccw_iff]

end EdgeAcross

end MappingClasses
