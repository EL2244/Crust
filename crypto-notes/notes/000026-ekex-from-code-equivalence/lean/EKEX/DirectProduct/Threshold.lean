import EKEX.DirectProduct.Noise

/-! # The two errors of Bob's threshold test

The kernel computes the law of the sum of all 117 696 Lee weights, rounding in the unfavourable direction. -/

namespace EKEX
open PackedLaw Threshold

/-- The Lee weight of `k` modulo 37. -/
def Threshold.weightOf (k : ℕ) : ℕ := min (k % 37) (37 - k % 37)

theorem Threshold.lee_natCast (k : ℕ) : lee (k : ZMod 37) = weightOf k := by rw [lee_eq_min, ZMod.val_natCast, weightOf]

/-- When the coins agree, Bob discards the run with probability at most 0.0039. -/
theorem missed_le {n : ℕ} (room : 1198 ≤ n) :
    ((((noise 37 n 1186 12).map fun e => lee ((∑ i, e i) / 2)).iid (Fin 117696)).pr fun x => 1082502 < ∑ i, x i) ≤ 0.0039 := by
  have one : ((noise 37 n 1186 12).map fun e => lee ((∑ i, e i) / 2)) = (weightedHeads 1186 12).map fun k => weightOf (k + 24) := by
    have := congrArg (Law.map · fun x : ZMod 37 => lee (x / 2)) (noise_map_dotProduct (ℓ₁ := 1186) (ℓ₂ := 12) room fun _ => false)
    simp only [signedSum, Law.map_map, dotProduct, sign, Bool.false_eq_true, ite_false, mul_one] at this
    refine this.trans (Law.map_congr _ fun k => ?_)
    rw [← lee_natCast]
    refine congrArg lee ((div_eq_iff (by decide)).mpr ?_)
    push_cast
    linear_combination (-34 : ZMod 37) * (by decide : (37 : ZMod 37) = 0)
  have table := (((((below_uniform fun b : Bool => b.toNat).sumIid 1186).add
    ((below_uniform fun b : Bool => 2 * b.toNat).sumIid 12)).map fun k => weightOf (k + 24)).sumIid 117696).pr_ge_le
    (1082502 + 1) (ε := 39 / 10000) (by decide +kernel)
  rw [← weightedHeads, ← one, Law.sumIid, Law.pr_map] at table
  exact (Law.pr_mono _ fun _ h => Nat.succ_le_of_lt h).trans <| table.trans (by norm_num)

/-- When Bob decrypts uniform numbers, he keeps the run with probability at most 0.00165. -/
theorem false_alarm_le : (((law (lee : ZMod 37 → ℕ)).iid (Fin 117696)).pr fun x => ∑ i, x i ≤ 1082502) ≤ 0.00165 := by
  have table := ((below_uniform (lee : ZMod 37 → ℕ)).sumIid 117696).pr_lt_le (1082502 + 1) (ε := 165 / 100000) (by decide +kernel)
  rw [Law.sumIid, Law.pr_map] at table
  exact (Law.pr_mono _ fun _ h => Nat.lt_succ_of_le h).trans <| table.trans (by norm_num)

end EKEX
