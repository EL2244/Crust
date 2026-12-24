import Majority.SensitivityMoment.Subadditivity

/-!
# Tilting the average towards close votes

There are 2m + 1 voters. The weight of an input falls by the factor θ for each layer away from the middle, so the two
middle layers hold a fraction at least 1 - θ of the weight. There, each of m + 1 voters can swing the result.
-/

namespace Majority.Moment
open Finset Real

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ones_flipAt (i : ι) (x : ι → Bool) : ones (flipAt i x) + 2 * (x i).toNat = ones x + 1 := by
  simp only [ones_eq_card, card_filter]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), flipAt_self,
    sum_congr rfl (g := fun j => if x j = true then 1 else 0) fun j hj => by rw [flipAt_of_ne (ne_of_mem_erase hj)]]
  cases x i <;> simp <;> omega

private theorem sum_layers (φ : ℕ → ℝ) :
    ∑ x : ι → Bool, φ (ones x) = ∑ k ∈ range (Fintype.card ι + 1), (Fintype.card ι).choose k * φ k := by
  let support : (ι → Bool) ≃ Finset ι :=
    ⟨fun x => ({i | x i} : Finset ι), fun S i => i ∈ S, fun x => by simp, fun S => by simp⟩
  simp only [ones_eq_card]
  refine (support.sum_comp fun S => φ #S).trans ?_
  simpa using sum_powerset_apply_card φ (x := (univ : Finset ι))

end

/-- The distance of the layer `k` from the layers `m` and `m + 1`. -/
def distance (m k : ℕ) : ℕ := if k ≤ m then m - k else k - (m + 1)

/-- The tilted weight. -/
noncomputable def tilt (θ : ℝ) (m : ℕ) (x : Fin (2 * m + 1) → Bool) : ℝ := θ ^ distance m (ones x)

variable {θ q : ℝ} {m : ℕ}

theorem slowlyVarying_tilt (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (m : ℕ) : SlowlyVarying θ (tilt θ m) where
  nonneg _ := pow_nonneg h0 _
  step x i := by
    rw [tilt, ← pow_succ']
    refine pow_le_pow_of_le_one h0 h1 ?_
    have := ones_flipAt i x
    have := (x i).toNat_le
    unfold distance
    split_ifs <;> omega

private theorem sensitivity_close_vote {x : Fin (2 * m + 1) → Bool} (h : distance m (ones x) = 0) :
    m + 1 ≤ sensitivity (majority (2 * m + 1)) x := by
  have swing (b : Bool) (hx : ones x = m + b.toNat) : #{i | x i = b} ≤ sensitivity (majority (2 * m + 1)) x :=
    card_le_card fun i hi => by
      have := ones_flipAt i x
      rw [(mem_filter.1 hi).2] at this
      have := b.toNat_le
      simp only [mem_filter, mem_univ, true_and, majority, ne_eq, decide_eq_decide]
      omega
  have all : ones x + #{i | x i = false} = 2 * m + 1 := by
    simpa [ones_eq_card] using card_filter_add_card_filter_not (s := univ) (x · = true)
  unfold distance at h
  split_ifs at h
  · exact le_trans (by omega) (swing false (show _ = m + 0 by omega))
  · exact le_trans (by rw [← ones_eq_card]; omega) (swing true (show _ = m + 1 by omega))

private theorem sum_distances (φ : ℕ → ℝ) :
    ∑ x : Fin (2 * m + 1) → Bool, φ (distance m (ones x)) = 2 * ∑ j ∈ range (m + 1), (2 * m + 1).choose (m - j) * φ j := by
  rw [sum_layers fun k => φ (distance m k), Fintype.card_fin, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring, sum_range_add,
    ← sum_range_reflect, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [Nat.choose_symm_of_eq_add (a := m + 1 + j) (b := m - j) (by omega), Nat.add_sub_cancel,
    show distance m (m - j) = j by unfold distance; split_ifs <;> omega,
    show distance m (m + 1 + j) = j by unfold distance; split_ifs <;> omega]
  ring

/-- The tilted mean of s^q for majority is at least (1 - θ) (m + 1)^q. -/
theorem le_weightedScore_majority (h0 : 0 < θ) (h1 : θ < 1) (hq : 0 ≤ q) (m : ℕ) :
    (1 - θ) * (m + 1 : ℝ) ^ q * ∑ x, tilt θ m x ≤ weightedScore q (tilt θ m) (majority (2 * m + 1)) := by
  have middle_is_heavy := calc (1 - θ) * ∑ x, tilt θ m x
    _ ≤ (1 - θ) * (2 * ∑ j ∈ range (m + 1), (2 * m + 1).choose m * θ ^ j) := by
      refine mul_le_mul_of_nonneg_left ((sum_distances (θ ^ ·)).trans_le ?_) (by linarith)
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)) zero_le_two
      exact Nat.cast_le.2 ((Nat.choose_le_middle _ _).trans_eq (congrArg _ (by omega)))
    _ = 2 * (2 * m + 1).choose m * (1 - θ ^ (m + 1)) := by rw [← mul_sum, ← mul_neg_geom_sum]; ring
    _ ≤ 2 * (2 * m + 1).choose m := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  calc _ ≤ 2 * (2 * m + 1).choose m * (m + 1 : ℝ) ^ q := by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right middle_is_heavy (by positivity)
    _ = ∑ x : Fin (2 * m + 1) → Bool, if distance m (ones x) = 0 then (m + 1 : ℝ) ^ q else 0 := by
      rw [sum_distances fun j => if j = 0 then (m + 1 : ℝ) ^ q else 0]; simp [mul_assoc]
    _ ≤ _ := sum_le_sum fun x _ => by
      unfold tilt
      split_ifs with close
      · rw [close, pow_zero, one_mul]
        exact rpow_le_rpow (by positivity) (by exact_mod_cast sensitivity_close_vote close) hq
      · positivity

end Majority.Moment
