import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Limits

/-! # Roots, logarithms and powers of two -/

namespace PerfectCorrectness
open Cryptography Filter Shared

variable {c u n : ℕ}

theorem nthRoot_mono (hc : c ≠ 0) : Monotone (Nat.nthRoot c) := fun _ _ le =>
  (Nat.le_nthRoot_iff hc).2 ((Nat.pow_nthRoot_le (.inl hc)).trans le)

theorem nthRoot_nthRoot (hc : c ≠ 0) (hu : u ≠ 0) : Nat.nthRoot c (Nat.nthRoot u n) = Nat.nthRoot (c * u) n :=
  eq_of_forall_le_iff fun a => by
    rw [Nat.le_nthRoot_iff hc, Nat.le_nthRoot_iff hu, Nat.le_nthRoot_iff (mul_ne_zero hc hu), pow_mul]

/-- An exponential overtakes every polynomial. -/
theorem eventually_le_two_pow_div {t : ℕ → ℕ} (ht : PolyBounded t) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ n in atTop, t n ≤ 2 ^ (n / q) := by
  obtain ⟨c, le⟩ := ht.exists_le_pow
  filter_upwards [eventually_exists_log 2 (c * q), eventually_ge_atTop 2] with n ⟨l, large, log, square⟩ two
  refine (le n two).trans ((Nat.pow_le_pow_left log c).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le hq).2 (by linarith [Nat.mul_le_mul_left l large]))

/-- `n` overtakes every polynomial in `log n`. -/
theorem eventually_polylog_le {t : ℕ → ℕ} (ht : PolyBounded t) : ∀ᶠ n in atTop, t (Nat.log 2 n) ≤ n := by
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually (eventually_le_two_pow_div ht one_pos), eventually_gt_atTop 0]
    with n le pos
  exact le.trans (Nat.pow_le_of_le_log pos.ne' (Nat.div_le_self ..))

theorem exists_div_le_floor {ε : ℝ} (pos : 0 < ε) : ∃ q > 0, ∀ n : ℕ, n / q ≤ ⌊ε * n⌋₊ := by
  obtain ⟨q, small⟩ := exists_nat_one_div_lt pos
  refine ⟨q + 1, q.succ_pos, fun n => Nat.le_floor (Nat.cast_div_le.trans ?_)⟩
  rw [Nat.cast_succ, div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right small.le n.cast_nonneg

end PerfectCorrectness
