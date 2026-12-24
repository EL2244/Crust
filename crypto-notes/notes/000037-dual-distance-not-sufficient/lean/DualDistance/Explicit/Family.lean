import DualDistance.Explicit.Girth
import Shared.LinearAlgebra.Growth

/-!
# The explicit systems as a family

The field is fixed, and the `n`th system has `m` about `2 log₂ n`. Its size lies between `n` and a polynomial in `n`, so
every bound of the form `2 ^ Ω(m)` is `N ^ Ω(1)`.
-/

namespace DualDistance.Explicit
open Shared

/-- The parameter `m` of the `n`th system. -/
def depth (n : ℕ) : ℕ := 2 * (Nat.log 2 n + 1)

theorem two_le_depth (n : ℕ) : 2 ≤ depth n := Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)

theorem depth_div_two (n : ℕ) : depth n / 2 = Nat.log 2 n + 1 := Nat.mul_div_cancel_left _ two_pos

/-- A bound `2 ^ O(m)` is polynomial in `n`. -/
theorem pow_depth_le (b n : ℕ) : b ^ (depth n + 1) ≤ (2 * n + 2) ^ (3 * b) :=
  calc b ^ (depth n + 1) ≤ (2 ^ b) ^ (3 * (Nat.log 2 n + 1)) :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos b) (by unfold depth; omega))
    _ = (2 * 2 ^ Nat.log 2 n) ^ (3 * b) := by rw [← pow_succ', ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left (by have := Nat.pow_log_le_add_one 2 n; omega) _

variable {F : Type} {r : ℕ} [Field F] [Fintype F] [SquareField F r] (S : ∀ n, Unrolled F r (depth n))

theorem sparse : Sparse (fun n => (S n).toSystem) 3 where
  arity n := (S n).hasArity
  linear_size := ⟨r ^ 3, fun n => by
    have count := (S n).card_mul_N
    have := Nat.mul_le_mul_right (S n).N (Nat.pow_le_pow_left (SquareField.two_le F) 3)
    rw [Curve.card, Fintype.card_fin] at count
    omega⟩
  bounded_stars := ⟨_, fun n x => ((S n).card_star x).le⟩
  grows n := (Nat.lt_pow_succ_log_self one_lt_two n).le.trans <| by
    simpa [depth_div_two] using (size_bounds (S n) (two_le_depth n)).1.le
  polyBounded := PolyBounded.mono (g := fun n => (2 * n + 2) ^ (3 * (r ^ 2) ^ 9)) (by fun_prop) fun n =>
    (size_bounds (S n) (two_le_depth n)).2.trans ((pow_mul _ _ _).trans_le (pow_depth_le _ n))

theorem N_lt_M (n : ℕ) : (S n).N < (S n).M := by
  have count := (S n).card_mul_N
  have := Nat.mul_le_mul_right (S n).N (Nat.pow_le_pow_left (SquareField.two_le F) 3)
  have : 0 < (S n).M := (Nat.zero_le _).trans_lt (size_bounds (S n) (two_le_depth n)).1
  rw [Curve.card, Fintype.card_fin] at count
  omega

/-- A bound `2 ^ Ω(m)` is `N ^ Ω(1)`. -/
theorem exists_rpow_le {b : ℝ} (hb : 1 < b) : ∃ c > (0 : ℝ), ∀ n, ((S n).N : ℝ) ^ c ≤ b ^ (depth n / 2) := by
  obtain ⟨_, linear⟩ := (sparse S).linear_size
  have hr := SquareField.two_le F
  have large : (1 : ℝ) < r ^ 54 := by exact_mod_cast Nat.one_lt_pow (by omega) hr
  have size (n : ℕ) : (S n).N ≤ (r ^ 54) ^ (depth n / 2) := by
    refine (linear n).1.trans ((size_bounds (S n) (two_le_depth n)).2.trans ?_)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold depth; omega)
  have pos := Real.logb_pos large hb
  refine ⟨Real.logb (r ^ 54) b, pos, fun n => ?_⟩
  calc _ ≤ (((r : ℝ) ^ 54) ^ (depth n / 2)) ^ Real.logb (r ^ 54) b :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast size n) pos.le
    _ = _ := by rw [← Real.rpow_pow_comm (by positivity), Real.rpow_logb (by linarith) large.ne' (by linarith)]

/-- **Lemma 5.1, the conclusion.** The dual distance is `N ^ Ω(1)`. -/
theorem polynomialDualDistance : PolynomialDualDistance fun n => (S n).toSystem :=
  let ⟨c, pos, le⟩ := exists_rpow_le S one_lt_two
  ⟨c, pos, fun n T small => dualDistanceAtLeast (S n) (two_le_depth n) T (small.trans (le n))⟩

/-- **Remark 5.3.** For every `α < 2`, the systems are `(N ^ Ω(1), α)`-expanding. -/
theorem polynomiallyExpanding {α : ℝ} (hα : α < 2) : PolynomiallyExpanding (fun n => (S n).toSystem) α := by
  obtain ⟨b, hb, expands⟩ := System.exists_expanding (k := 3) (α := α) (by push_cast; linarith)
  obtain ⟨c, pos, le⟩ := exists_rpow_le S hb
  exact ⟨c, pos, fun n T small => expands _ _ (noShortCycle (S n)) (S n).hasArity T <|
    (small.trans (le n)).trans (pow_le_pow_right₀ hb.le (Nat.div_le_self ..))⟩

end DualDistance.Explicit
