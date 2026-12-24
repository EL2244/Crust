import SizeDepth.Statements
import SizeDepth.Basic
import Shared.Complexity.Timed.Powers

/-! Small facts about time bounds: the powers `n ^ a`, larger bounds give larger classes, and constructibility. -/

namespace SizeDepth

open Complexity Shared

variable {f T T' : ℕ → ℕ} {a b : ℝ}

theorem exponentAtMost_power (ha : 0 < a) : ExponentAtMost (power a) a := exponentAtMost_ceil_rpow ha

/-- `n ^ (a + o(1)) = O(n ^ b)` if `a < b`. -/
theorem _root_.Shared.ExponentAtMost.bigO_power (hf : ExponentAtMost f a) (h : a < b) : BigO f (power b) := hf.bigO h

@[simp] theorem power_natCast (k n : ℕ) : power k n = n ^ k := by
  rw [power, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

theorem power_le_power (ha : 0 < a) (h : a ≤ b) (n : ℕ) : power a n ≤ power b n := by
  rcases n.eq_zero_or_pos with rfl | pos
  · simp [power, Real.zero_rpow ha.ne']
  · exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) h)

theorem le_power (ha : 1 ≤ a) (n : ℕ) : n ≤ power a n := by simpa [power] using power_le_power zero_lt_one ha n

theorem AlternatingMachine.HaltsWithin.of_le {Z : AlternatingMachine} {x c} {t t' : ℕ} (h : Z.HaltsWithin x c t)
    (le : t ≤ t') : Z.HaltsWithin x c t' := by
  induction h generalizing t' with
  | halted h => exact .halted h
  | step _ ih =>
    obtain ⟨t', rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    exact .step fun choice => ih choice (by omega)

theorem ATIME_subset_of_bigO (h : BigO T T') : ATIME T ⊆ ATIME T' := fun _ ⟨Z, c, decides⟩ =>
  let ⟨c', le⟩ := (h.const_mul c).add (.const c)
  ⟨Z, c', fun x => ⟨(decides x).1.of_le (le _), (decides x).2⟩⟩

/-- A number that takes polynomial time from `n` in binary is constructible in linear time. -/
theorem constructibleIn_of_btime {t T : ℕ → ℕ} (h : BTime enc fun n : Binary ℕ => t n.val) (long : ∀ n, n ≤ T n) :
    ConstructibleIn t T := by
  have length (n : ℕ) : (encode n).length = 2 * n + 1 := (codeLength_eq n).trans (size_enc_nat n)
  have half : BTime enc fun m : Binary ℕ => m.val / 2 := by polytime
  have quick := h.pull (fun m : Binary ℕ => Binary.mk (m.val / 2)) half
  refine ((PTree.inTime_of_length (g := fun m => enc (Binary.mk (t (m / 2)))) quick
    fun n : ℕ => encode n).congr (o' := fun n => encode (Binary.mk (t n))) fun n => ?_).mono ⟨2, fun n => ?_⟩
  · rw [length, show (2 * n + 1) / 2 = n by omega]; rfl
  · have := long n
    simp only [length]
    omega

end SizeDepth
