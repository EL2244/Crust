-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthFloors
import SignatureFloors.LengthCorollary
/-! `length_floor` with signing calls counted in the level, its (N + T) form, and the lam^2 log Q' form. -/
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
/-- Level lam for qs signatures, with 2^x of them used. -/
def LengthFloorJointCount : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q qs l : ℕ)
    (lam x : ℝ),
    sc.Bounds Q0 qS v → sc.DetQuery → Fintype.card S ≤ 2 ^ (l + 1) → 2 ≤ v → qS + v ≤ q →
    1 / 2 ≤ sc.alpha → lam ≤ q → c * Real.logb 2 q ≤ lam → (2 : ℝ) ^ (lam / 2) ≤ Fintype.card M →
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) →
    Real.logb 2 ((1 + Q0) * q ^ c) ≤ x → (2 : ℝ) ^ x ≤ qs → x ≤ lam / 4 - 1 →
    1 / c * lam * (x - Real.logb 2 ((1 + Q0) * q ^ c)) * (lam / 2 - 2 * x) / Real.logb 2 q ^ 2 - 8 ≤ l

theorem length_floor_joint_count_of (H : LengthFloorSingle) : LengthFloorJointCount := by
  obtain ⟨c0, H⟩ := H
  refine ⟨2816 * (c0 + 1), by omega, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q qs l lam x hb hd hS hv hq hα l1 l2 hM hL x1 x2 x3
  have h2 : 2 ≤ q := by omega
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have L1 : 1 ≤ logb 2 q := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using q2
  have d0 : 0 < (1 + Q0) * (q : ℝ) ^ (2816 * (c0 + 1)) := by positivity
  obtain ⟨k, J, a1, a2, a3, a4, a5, a6, a7⟩ := lc_par c0 (Q0 := Q0) h2
    (rpow_logb two_pos (by norm_num) (by linarith)) L1 l1 l2 (sub_nonneg.2 x1) (by
      rw [rpow_sub two_pos, rpow_logb two_pos (by norm_num) d0, div_mul_cancel₀ _ d0.ne']) x3
  by_contra hc
  have γ1 : 1 ≤ lam / 2 - 2 * x - 1 := by linarith
  obtain ⟨-, -, -, -, P16, -⟩ := lf_setup (Q0 := Q0) (η := 1 / 4) (δ := 1 / 4) h2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) a1 a2 γ1
  have W0 := pow_pos (lt_of_lt_of_le (by norm_num) P16) (c0 * k)
  have u4 : (4 : ℝ) ≤ 2 ^ (lam / 8) := by
    have := rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (2 : ℝ) ≤ lam / 8 by linarith)
    norm_num at this; exact this
  have en : ∀ (n : ℕ) (a : ℝ), a ≤ lam / 8 * n → (2 : ℝ) ^ a ≤ (2 ^ (lam / 8)) ^ n := fun n a h => by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; exact rpow_le_rpow_of_exponent_le (by norm_num) h
  have e3 := en 3 x (by push_cast; linarith)
  have e5 : ((2 : ℝ) ^ x) ^ 2 * 2 ^ (lam / 2 - 2 * x - 1) ≤ (2 ^ (lam / 8)) ^ 4 := by
    rw [← rpow_natCast ((2 : ℝ) ^ x), ← rpow_mul (by norm_num), ← rpow_add two_pos]
    exact en 4 _ (by push_cast; linarith)
  have e4 : (2 : ℝ) ^ (lam / 2) = (2 ^ (lam / 8)) ^ 4 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have e8 : (2 : ℝ) ^ lam = (2 ^ (lam / 8)) ^ 8 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have e7 : logb 2 (32 / (1 / 4)) = 7 := by
    rw [show (32 : ℝ) / (1 / 4) = 2 ^ 7 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]; norm_num
  rw [e4] at hM
  rw [e8] at hL
  clear en e4 e8
  generalize (2 : ℝ) ^ (lam / 8) = u at *
  have u0 : 0 < u := by linarith
  obtain ⟨N, T, A, h1, h3, h4, h5⟩ := H X Y M R0 R SK PK S sc Q0 qS v q k J l (1 / 4) (1 / 4) _ hb hd hS
    hv hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) a1 a2 γ1
    (by rw [e7]; linarith [not_le.1 hc])
    ((mul_le_mul (a5.trans e3) a7 W0.le (by positivity)).trans (le_trans (le_of_eq (by ring)) hM))
    (by linarith [sc.lc_good (1 / 4)])
  have lv := hL A N (T + 1) (Nat.cast_le.1 ((h1.trans a6).trans x2)) (by omega) fun k => ⟨(h4 k).1, (h4 k).2.mono (by omega)⟩
  have hN : (N : ℝ) ≤ u ^ 4 * u := ((h1.trans a6).trans e3).trans (by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by norm_num))
  have hT := h3.trans (mul_le_mul ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (h1.trans a6) 2) (by positivity)).trans e5) a7 W0.le (by positivity))
  have z := ((one_div_le_one_div_of_le W0 a7).trans h5).trans lv
  rw [div_le_div_iff₀ u0 (by positivity)] at z
  push_cast at z
  have u5 : 1 ≤ u ^ 4 * u := by rw [← pow_succ]; exact one_le_pow₀ (by linarith)
  have y1 := mul_le_mul_of_nonneg_right (show (N : ℝ) + (T + 1) ≤ 3 * (u ^ 4 * u) by linarith) u0.le
  have y2 := mul_lt_mul_of_pos_left (show 3 < u ^ 2 by nlinarith) (pow_pos u0 6)
  linarith

theorem length_floor_joint_count : LengthFloorJointCount := length_floor_joint_count_of length_floor

/-- l ≥ lam^2 log Q'/(4c log^2 q) - 8, Q' = min(qs, 2^(lam/8))/((1 + Q0) q^c). -/
def LengthFloorClosed : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q qs l : ℕ)
    (lam : ℝ),
    sc.Bounds Q0 qS v → sc.DetQuery → Fintype.card S ≤ 2 ^ (l + 1) → 2 ≤ v → qS + v ≤ q → 1 ≤ qs →
    1 / 2 ≤ sc.alpha → lam ≤ q → c * Real.logb 2 q ≤ lam → 8 ≤ lam → (2 : ℝ) ^ (lam / 2) ≤ Fintype.card M →
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) →
    1 / (4 * c) * lam ^ 2 * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 8)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2 - 8 ≤ l
theorem lengthFloorClosed : LengthFloorClosed := by
  obtain ⟨c, c0, H⟩ := length_floor_joint_count
  refine ⟨c, c0, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q qs l lam hb hd hS hv hq h1 hα l1 l2 l8 hM hL
  have G0 : 0 < min (qs : ℝ) (2 ^ (lam / 8)) := lt_min (by exact_mod_cast h1) (by positivity)
  have G1 := min_le_left (qs : ℝ) (2 ^ (lam / 8))
  have G2 := min_le_right (qs : ℝ) (2 ^ (lam / 8))
  generalize min (qs : ℝ) (2 ^ (lam / 8)) = G at *
  have q0 : (0 : ℝ) < q := by linarith
  have d0 : 0 < (1 + Q0) * (q : ℝ) ^ c := by positivity
  have cp : (0 : ℝ) < c := by exact_mod_cast c0
  rw [logb_div G0.ne' d0.ne']
  have x8 : logb 2 G ≤ lam / 8 := (logb_le_iff_le_rpow (by norm_num) G0).2 G2
  rcases le_total (logb 2 ((1 + Q0) * (q : ℝ) ^ c)) (logb 2 G) with h | h
  · refine le_trans ?_ (H X Y M R0 R SK PK S sc Q0 qS v q qs l lam (logb 2 G) hb hd hS hv hq hα l1 l2 hM hL h
      (by rw [rpow_logb two_pos (by norm_num) G0]; exact G1) (by linarith))
    refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ (by positivity)) _
    have a : 0 ≤ 1 / (c : ℝ) * lam * (logb 2 G - logb 2 ((1 + Q0) * (q : ℝ) ^ c)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (show lam / 4 ≤ lam / 2 - 2 * logb 2 G by linarith) a)
    field_simp
  · have a : 1 / (4 * (c : ℝ)) * lam ^ 2 * (logb 2 G - logb 2 ((1 + Q0) * (q : ℝ) ^ c)) / logb 2 q ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) l]
end PlainSigFloors
#print axioms PlainSigFloors.length_floor_joint_count
#print axioms PlainSigFloors.lengthFloorClosed
