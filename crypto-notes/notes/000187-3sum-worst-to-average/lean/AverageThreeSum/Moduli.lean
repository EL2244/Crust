import AverageThreeSum.Statements
import Shared.Complexity.WordRAM.Fast.Numbers
import Shared.Complexity.WordRAM.Fast.Machine
import Shared.Complexity.WordRAM.Random
import Shared.LinearAlgebra.GrowthTactic

/-! # The orders of the groups in Part I have the required size and are easy to compute -/

namespace AverageThreeSum
open Complexity.WordRAM Filter

/-- A number within a constant factor of `n ^ k` that is computed in polylogarithmic time. -/
private theorem orderBetween_of_fast {P : ℕ → ℕ} (k C : ℕ) (near : ∀ n > 0, n ^ k ≤ C * P n ∧ P n ≤ C * n ^ k)
    (fast : Fast (fun _ => 0) P) : OrderBetween k k P := by
  have pos : (0 : ℝ) < C :=
    Nat.cast_pos.2 (Nat.pos_of_mul_pos_right ((Nat.pow_pos one_pos).trans_le (near 1 one_pos).1))
  have absorbs {a b : ℝ} (lt : a < b) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by growth
  refine ⟨fun δ slack => ?_, fun δ slack => ?_, ?_⟩
  · filter_upwards [absorbs (sub_lt_self (k : ℝ) slack), eventually_gt_atTop 0] with n absorbs large
    rw [Real.rpow_natCast] at absorbs
    exact le_of_mul_le_mul_left (absorbs.trans (by exact_mod_cast (near n large).1)) pos
  · filter_upwards [absorbs (lt_add_of_pos_right (k : ℝ) slack), eventually_gt_atTop 0] with n absorbs large
    rw [Real.rpow_natCast] at absorbs
    exact le_trans (by exact_mod_cast (near n large).2) absorbs
  have prints : Fast (fun x : List ℕ => x.length + 1) fun x => [P (x.headD 0)] :=
    (fast.comp (Fast.self.headD (.const 0)) fun _ => Nat.zero_le _).cons .nil
  obtain ⟨machine, c, runs⟩ := Fast.exists_machine (input := fun x => x) prints (fun _ => Nat.le_succ _) (by simp)
    ⟨1, fun x => by have := length_le_scale x; rw [pow_one]; omega⟩
  have quick : ∀ᶠ n : ℕ in atTop, 3 * ((max n 1 + 2).log2 + 1) ^ c ≤ 1 * n := by growth
  exact ⟨machine, 1, quick.mono fun n => (runs [n]).mono⟩

theorem orderBetween_odd : OrderBetween 3 3 fun n => 2 * n ^ 3 + 1 := by
  exact_mod_cast orderBetween_of_fast (P := fun n => 2 * n ^ 3 + 1) 3 3
    (fun n pos => by have := Nat.pow_pos (n := 3) pos; omega) (by fast)

theorem orderBetween_two_pow (k : ℕ) (three : 3 ≤ k) : OrderBetween 3 k fun n => 2 ^ (k * n.log2) := by
  have power : Fast (fun _ => 0) fun n : ℕ => 2 ^ n.log2 :=
    Fast.self.log2.two_pow (Fast.self.addNat (.const 1)) fun n => by
      rcases eq_or_ne n 0 with rfl | ne
      exacts [by decide, (Nat.log2_self_le ne).trans n.le_succ]
  have near (n : ℕ) (pos : 0 < n) : n ^ k ≤ 2 ^ k * (2 ^ n.log2) ^ k ∧ (2 ^ n.log2) ^ k ≤ 2 ^ k * n ^ k :=
    ⟨(Nat.pow_le_pow_left Nat.lt_log2_self.le k).trans_eq (by rw [pow_succ', mul_pow]),
      (Nat.pow_le_pow_left (Nat.log2_self_le pos.ne') k).trans (Nat.le_mul_of_pos_left _ k.two_pow_pos)⟩
  obtain ⟨lower, upper, computed⟩ := orderBetween_of_fast k (2 ^ k) near (power.powConst k)
  simp only [pow_mul']
  have three : (3 : ℝ) ≤ k := by exact_mod_cast three
  refine ⟨fun δ slack => ?_, upper, computed⟩
  simpa only [sub_sub_cancel] using lower (k - (3 - δ)) (by linarith)

theorem orderBetween_pow (k : ℕ) : OrderBetween k k fun n => max (n ^ k) 1 :=
  orderBetween_of_fast k 1 (fun n pos => by have := Nat.pow_pos (n := k) pos; omega)
    ((Fast.self.powConst k).maxNat (.const 1))

end AverageThreeSum
