import UnconditionalEncryption.Size
import UnconditionalEncryption.Security
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.LinearAlgebra.Limits

/-!
# The theorems

The construction is small (`Size`) and secure (`Security`). This gives the trade-off, and the main theorem is its case of the
shortest messages.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Real

/-- **Theorem 10.4.** -/
theorem tradeoff : Tradeoff := by
  obtain ⟨S, construction, polyTime, _, small⟩ := construction_is_small
  obtain ⟨c, pos, secure⟩ := construction_is_secure
  exact ⟨S, c, pos,
    { polyTime
      size_le := small.mono fun _ _ => And.left
      correct := small.mono fun _ _ h => h.2.2
      secure := (secure S construction 0).mono fun _ _ => And.left
      quantumSecure arity := (secure S construction arity).mono fun _ _ => And.right }⟩

/-! ## Messages of `⌈n / log n⌉` bits -/

/-- This length is the least `ℓ` with `2ⁿ ≤ nˡ`, so it is computed in polynomial time. -/
theorem ptime_messageLength : PTime enc fun n : ℕ => ⌈n / logb 2 n⌉₊ :=
  have least : PTime enc fun n : ℕ => Nat.clog n (2 ^ n) := BTime.clog PTime.self.btime (by ptime)
  least.congr fun n => by
    rw [← natCeil_logb_natCast, logb, logb, div_div_eq_mul_div, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

/-- For this length, the ratio `n / ℓ` lies between `√(log n)` and `log n`. -/
theorem ratio_bounds {n : ℕ} (large : 4 ≤ logb 2 n) :
    logb 2 n ^ (1 / 2 : ℝ) ≤ n / (⌈n / logb 2 n⌉₊ : ℝ) ∧ n / (⌈n / logb 2 n⌉₊ : ℝ) ≤ logb 2 n := by
  have log_le : logb 2 n ≤ n := logb_two_le_self n.cast_nonneg
  generalize logb 2 n = L at large log_le
  have L_pos : 0 < L := by linarith
  have one_le : 1 ≤ n / L := (one_le_div L_pos).2 log_le
  have le_ℓ : n / L ≤ ⌈n / L⌉₊ := Nat.le_ceil _
  have ℓ_lt : ⌈n / L⌉₊ < n / L + 1 := Nat.ceil_lt_add_one (by linarith)
  have ℓ_pos : (0 : ℝ) < ⌈n / L⌉₊ := by linarith
  have root_le : L ^ (1 / 2 : ℝ) ≤ L / 2 := by
    rw [← sqrt_eq_rpow]
    exact sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [le_div_iff₀ ℓ_pos, div_le_iff₀ ℓ_pos]
  constructor
  · calc L ^ (1 / 2 : ℝ) * ⌈n / L⌉₊ ≤ L / 2 * (2 * (n / L)) := mul_le_mul root_le (by linarith) ℓ_pos.le (by linarith)
      _ = n := by field_simp
  · exact (div_le_iff₀' L_pos).1 le_ℓ

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := by
  obtain ⟨S, c, pos, gap⟩ := tradeoff
  refine ⟨1 / 2 * c, by positivity, fun n => S n _,
    (gap.polyTime.ptime.pull (fun n : ℕ => (n, ⌈n / logb 2 n⌉₊)) (PTime.self.pair ptime_messageLength)).polyTime,
    fun arity => ?_⟩
  obtain ⟨R₀, holds⟩ := gap.size_le.and (gap.correct.and (gap.secure.and (gap.quantumSecure arity)))
  have grows : Tendsto (fun n : ℕ => logb 2 n) atTop atTop := (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop 4, ((tendsto_rpow_atTop one_half_pos).comp grows).eventually_ge_atTop R₀]
    with n large larger
  obtain ⟨lower, upper⟩ := ratio_bounds large
  obtain ⟨small, correct, secure, quantumSecure⟩ := holds n _ (larger.trans lower) upper
  have gates_le : n * logb 2 n ^ (1 / 2 * c) ≤ (n / (⌈n / logb 2 n⌉₊ : ℝ)) ^ c * n := by
    have : 0 ≤ logb 2 n := by linarith
    rw [rpow_mul this, mul_comm]
    gcongr
  have advantage_le : (1 / 2 ^ ⌈n / logb 2 n⌉₊ : ℝ) ≤ 2 ^ (-(n / logb 2 n)) := by
    rw [one_div, ← rpow_natCast, ← rpow_neg two_pos.le]
    exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.le_ceil _))
  exact ⟨small, correct, fun A size_le => (secure A (size_le.trans gates_le)).trans advantage_le,
    fun A size_le => (quantumSecure A (size_le.trans gates_le)).trans advantage_le⟩

end UnconditionalEncryption
