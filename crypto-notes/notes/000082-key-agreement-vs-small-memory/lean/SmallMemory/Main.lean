import SmallMemory.Security
import SmallMemory.Parties.LevelOrder
import SmallMemory.Parties.SameSecurity

/-!
# Key agreement from a hash (Theorem 1.1)

The parties carry out the construction in level order, at height `⌈log log N⌉`.
-/

noncomputable section
namespace SmallMemory
open Filter Complexity

/-- Corollary 4.4(b), for all `c` and `ε`. -/
theorem eventually_secure (c : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, Secure (construction n (Nat.clog 2 n)) (N n ^ c) (N n ^ (1 - ε)) (N n ^ (-n / 6 : ℝ)) := by
  have pos : 0 < min ε 0.7 := lt_min ε0 (by norm_num)
  obtain ⟨h₀, enough⟩ := pow_unbounded_of_one_lt (0.7 / min ε 0.7) (show (1 : ℝ) < 1.2 by norm_num)
  have eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ Real.logb 2 n := by growth
  filter_upwards [eventually (16 * max c 1 / min ε 0.7 + h₀)] with n large
  exact (secure_logLog (le_max_right c 1) pos (min_le_right _ _) ((div_le_iff₀ pos).1 enough.le) large).mono
    (N_rpow_le n (le_max_left _ _)) (N_rpow_le n (by linarith [min_le_left ε 0.7]))

/-- At this height, `4 ^ h` is at most about `4 n²`. -/
theorem polyBounded_four_pow_clog : Shared.PolyBounded fun n => 4 ^ Nat.clog 2 n := by
  refine Shared.PolyBounded.of_eventually_le (g := fun n => (2 * n) ^ 2) (by fun_prop) ((eventually_gt_atTop 1).mono fun n hn => ?_)
  calc 4 ^ Nat.clog 2 n = (2 ^ Nat.clog 2 n) ^ 2 := by rw [← pow_mul, pow_mul']; rfl
    _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (Nat.pow_clog_lt_mul (by omega) (by omega)).le 2

theorem keyAgreementFromAHash : KeyAgreementFromAHash := by
  obtain ⟨P, c, efficient, costs⟩ := levelOrder (Nat.clog 2) (by polytime) polyBounded_four_pow_clog
  have same (n) := sameSecurity n _ (P n) (costs n).1
  exact ⟨P, fun n => (costs n).1, efficient, ⟨c, fun n => (costs n).2.1⟩, fun n => (costs n).2.2, fun n => (same n).1,
    fun c ε _ ε0 => (eventually_secure c ε0).mono fun n => ((same n).2 ..).2⟩

end SmallMemory
