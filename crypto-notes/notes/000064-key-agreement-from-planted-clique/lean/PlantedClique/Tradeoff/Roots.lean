import Shared.Complexity.Math.Roots
import Shared.Complexity.PolyTime.Calculus.Loop
import Shared.Complexity.Timed.BigO

/-!
# Roots of the security parameter

A high enough root of `n` turns a given polynomial into O(n), which makes the parties fast. Yet `n` is still at most a
polynomial in its root, which keeps them secure.
-/

namespace PlantedClique

open Complexity Filter

/-- The root of `n` of order `2 ^ j`, rounded down. -/
def root (j n : ℕ) : ℕ := Nat.nthRoot (2 ^ j) n

theorem le_root_iff {j k n : ℕ} : k ≤ root j n ↔ k ^ 2 ^ j ≤ n := Nat.le_nthRoot_iff (by positivity)

/-- The order is a power of two so that a machine need only take square roots. -/
theorem root_succ (j n : ℕ) : root (j + 1) n = (root j n).sqrt :=
  eq_of_forall_le_iff fun k => by rw [Nat.le_sqrt', le_root_iff, le_root_iff, ← pow_mul, pow_succ']

theorem root_pow_le (j n : ℕ) : root j n ^ 2 ^ j ≤ n := le_root_iff.1 le_rfl

theorem root_le (j n : ℕ) : root j n ≤ n := (Nat.le_self_pow (by positivity) _).trans (root_pow_le j n)

theorem tendsto_root (j : ℕ) : Tendsto (root j) atTop atTop :=
  tendsto_atTop_atTop.2 fun k => ⟨k ^ 2 ^ j, fun _ => le_root_iff.2⟩

/-- A large `n` is at most a polynomial in its root. -/
theorem exists_le_root_pow (j : ℕ) : ∃ d, ∀ᶠ n in atTop, n ≤ root j n ^ d :=
  ⟨2 * 2 ^ j, ((tendsto_root j).eventually_ge_atTop 2).mono fun _ => le_nthRoot_pow_two_mul (by positivity)⟩

/-- The length of the code of two numbers, which are written in unary. -/
theorem size_enc_pair (r n : ℕ) : (enc (r, n)).size = 2 * r + 2 * n + 3 := by
  rw [show (enc (r, n)).size = (enc r).size + (enc n).size + 1 from rfl, size_enc_nat, size_enc_nat]
  ring

/-- A polynomial in `r` and a high root of `n` is O(n). How high a root is needed does not depend on `r`. -/
theorem linear_of_polynomial {b : ℕ × ℕ → ℕ} (hb : PBound enc b) :
    ∀ᶠ j in atTop, ∀ r, BigO (fun n => b (r, root j n)) fun n => n := by
  obtain ⟨d, degree⟩ := hb
  filter_upwards [eventually_ge_atTop d] with j high r
  refine ⟨(2 * r + 6) ^ d, fun n => ?_⟩
  -- The root `k` of `n + 1` is easier to work with, since it is positive.
  set k := root j (n + 1)
  have positive : 1 ≤ k := le_root_iff.2 (by simp)
  have above : root j n ≤ k := le_root_iff.2 ((root_pow_le j n).trans n.le_succ)
  calc b (r, root j n) ≤ (2 * r + 2 * root j n + 4) ^ d := by simpa only [size_enc_pair] using degree (r, root j n)
    _ ≤ ((2 * r + 6) * k) ^ d := by gcongr; nlinarith only [positive, above]
    _ ≤ (2 * r + 6) ^ d * k ^ 2 ^ j := by rw [mul_pow]; gcongr; exact high.trans Nat.lt_two_pow_self.le
    _ ≤ (2 * r + 6) ^ d * (n + 1) := by grw [root_pow_le]

end PlantedClique
