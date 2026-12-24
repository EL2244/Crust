import PolynomialFactoring.Definitions
import Shared.LinearAlgebra.Logb

/-! # The function `log log n` -/

namespace PolynomialFactoring

theorem one_le_logb {n : ℕ} (h : 2 ≤ n) : 1 ≤ Real.logb 2 n :=
  Real.one_le_logb one_lt_two (mod_cast h)

theorem loglog_le_loglog {m n : ℕ} (two : 2 ≤ m) (le : m ≤ n) : loglog m ≤ loglog n :=
  Real.logb_le_logb_of_le one_lt_two (one_pos.trans_le (one_le_logb two))
    (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 le))

theorem loglog_pos {n : ℕ} (three : 3 ≤ n) : 0 < loglog n :=
  Real.logb_pos one_lt_two <| (Real.logb_self_eq_one one_lt_two).ge.trans_lt <|
    Real.logb_lt_logb one_lt_two two_pos (by exact_mod_cast three)

/-- A machine computes `log log n` by rounding down twice, which loses at most `1`. -/
theorem loglog_bounds {n : ℕ} (two : 2 ≤ n) :
    Nat.log 2 (Nat.log 2 n) ≤ loglog n ∧ loglog n ≤ Nat.log 2 (Nat.log 2 n) + 1 := by
  have pos : (0 : ℝ) < Nat.log 2 n := Nat.cast_pos.2 (Nat.log_pos Nat.one_lt_two two)
  have below := Real.natLog_two_le_logb n
  have above : (Nat.log 2 n + 1 : ℝ) ≤ 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two (Nat.log 2 n)
  refine ⟨(Real.natLog_two_le_logb _).trans (Real.logb_le_logb_of_le one_lt_two pos below), ?_⟩
  have := Real.logb_le_logb_of_le one_lt_two (pos.trans_le below) ((Real.logb_lt_natLog_two_add_one n).le.trans above)
  rwa [Real.logb_two_two_pow, Nat.cast_succ] at this

end PolynomialFactoring
