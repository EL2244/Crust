import EquivalenceEncryption.Definitions.Scheme
import EquivalenceEncryption.Background.ComputingWithCodes
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-! # The parameters

The number `B` is `n` or about the fourth root of `p`. So if `p = Ω((n / log n)²)`, then `B² = Ω(n / log n)`. It follows that
`h = O(log n)`, and the number `t = 32 n 4ʰ` of tables is polynomial. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Shared Filter

/-! ## The numbers `B` and `h` -/

theorem entryBound_le (p : OddPrime) (n : ℕ) : entryBound p n ≤ n := Nat.findGreatest_le n

theorem le_entryBound {p : OddPrime} {n B : ℕ} (narrow : B ≤ n) (large : (16 * B + 4) ^ 4 ≤ p.val) : B ≤ entryBound p n :=
  Nat.le_findGreatest narrow large

theorem entryBound_spec {p : OddPrime} {n : ℕ} (h : entryBound p n ≠ 0) : (16 * entryBound p n + 4) ^ 4 ≤ p.val :=
  Nat.findGreatest_of_ne_zero (P := fun B => (16 * B + 4) ^ 4 ≤ p.val) rfl h

theorem two_mul_entryBound_lt (p : OddPrime) (n : ℕ) : 2 * entryBound p n < p.val := by
  by_cases zero : entryBound p n = 0
  · simpa [zero] using p.prime.pos
  · have := (Nat.le_self_pow (by decide) _).trans (entryBound_spec zero)
    omega

theorem biasExponent_le_iff {n B h : ℕ} (pos : 0 < B) : biasExponent n B ≤ h ↔ 10 * n ≤ h * B ^ 2 := by
  rw [biasExponent, Nat.ceil_le, div_le_iff₀ (by positivity)]
  norm_cast

theorem lt_biasExponent_iff {n B h : ℕ} (pos : 0 < B) : h < biasExponent n B ↔ h * B ^ 2 < 10 * n := by
  rw [← not_le, biasExponent_le_iff pos, not_le]

@[ptime] theorem ptime_biasExponent {α : Type*} {e : α → Tree} {n B : α → ℕ} (hn : PTime e n) (hB : PTime e B) :
    PTime e fun a => biasExponent (n a) (B a) := by
  refine PTime.congr (f := fun a => (10 * n a + (B a ^ 2 - 1)) / B a ^ 2) (by polytime) fun a => ?_
  obtain zero | pos := (B a).eq_zero_or_pos
  · simp [biasExponent, zero]
  · refine eq_of_forall_ge_iff fun h => ?_
    rw [biasExponent_le_iff pos, Nat.div_le_iff_le_mul_add_pred (by positivity), Nat.add_le_add_iff_right, mul_comm h]

/-! ## Large primes -/

namespace LargePrimes
variable {p : ℕ → OddPrime}

/-- `B² = Ω(n / log n)`. -/
theorem exists_le_entryBound_sq (h : LargePrimes p) :
    ∃ K : ℕ, ∀ᶠ k in atTop, 4 * k ≤ K * (Nat.log 2 (4 * k) + 1) * (entryBound (p k) (4 * k) + 1) ^ 2 := by
  obtain ⟨c, positive, large⟩ := h.large
  have root := Real.sqrt_pos.2 positive
  obtain ⟨K, hK⟩ := exists_nat_gt (400 / √c)
  have K_pos : 0 < K := by exact_mod_cast (div_pos (by norm_num) root).trans hK
  refine ⟨K, ?_⟩
  filter_upwards [large, eventually_ge_atTop 1] with k large pos
  rw [show (4 * k : ℝ) = (4 * k : ℕ) by simp] at large
  replace pos : 1 < 4 * k := by omega
  generalize 4 * k = n at large pos ⊢
  obtain ⟨B, hB⟩ : ∃ B, B = entryBound (p k) n + 1 := ⟨_, rfl⟩
  rw [← hB]
  -- The next candidate fails either because it exceeds `n`, or because the prime is too small for it.
  obtain wide | narrow := lt_or_ge n B
  · exact (wide.le.trans (Nat.le_self_pow two_ne_zero B)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have prime_le : (p k).val ≤ (400 * B ^ 2) ^ 2 := calc
    (p k).val ≤ (16 * B + 4) ^ 4 := (not_le.1 fun le => absurd (le_entryBound narrow le) (by omega)).le
    _ ≤ (20 * B) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = (400 * B ^ 2) ^ 2 := by ring
  have log_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast pos)
  have log_le : Real.log n ≤ Nat.log 2 n + 1 :=
    (Real.log_le_logb_two (by exact_mod_cast pos.le)).trans (Real.logb_lt_natLog_two_add_one n).le
  have roots : √c * (n / Real.log n) ≤ 400 * B ^ 2 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [mul_pow, Real.sq_sqrt positive.le]
    exact large.trans (by exact_mod_cast prime_le)
  suffices (n : ℝ) ≤ K * (Nat.log 2 n + 1) * B ^ 2 by exact_mod_cast this
  calc (n : ℝ) = √c * (n / Real.log n) / √c * Real.log n := by field_simp
    _ ≤ 400 * B ^ 2 / √c * Real.log n := by gcongr ?_ / _ * _
    _ = 400 / √c * Real.log n * B ^ 2 := by ring
    _ ≤ K * (Nat.log 2 n + 1) * B ^ 2 := by gcongr

theorem four_le_entryBound (h : LargePrimes p) : ∀ᶠ k in atTop, 4 ≤ entryBound (p k) (4 * k) := by
  obtain ⟨K, large⟩ := h.exists_le_entryBound_sq
  have slow : ∀ᶠ k : ℕ in atTop, K * (Nat.log 2 (4 * k) + 1) * 4 ^ 2 < 4 * k := by growth
  filter_upwards [large, slow] with k large slow
  by_contra small
  exact slow.not_ge (large.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))

/-- `h = O(log n)`. -/
theorem exists_biasExponent_le (h : LargePrimes p) :
    ∃ K : ℕ, ∀ᶠ k in atTop, biasExponent (4 * k) (entryBound (p k) (4 * k)) ≤ K * (Nat.log 2 (4 * k) + 1) := by
  obtain ⟨K, large⟩ := h.exists_le_entryBound_sq
  refine ⟨40 * K, ?_⟩
  filter_upwards [large, h.four_le_entryBound] with k large four
  generalize entryBound (p k) (4 * k) = B at large four
  have double := large.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show B + 1 ≤ 2 * B by omega) 2))
  exact (biasExponent_le_iff (by omega)).2 ((Nat.mul_le_mul_left 10 double).trans_eq (by ring))

/-- **One bit takes polynomially many tables.** -/
theorem polyBounded_tableCount (h : LargePrimes p) : PolyBounded fun k => tableCount (4 * k) (entryBound (p k) (4 * k)) := by
  obtain ⟨K, small⟩ := h.exists_biasExponent_le
  refine PolyBounded.of_eventually_le (g := fun k => 32 * (4 * k) * (4 * k * 2) ^ (2 * K)) (by fun_prop) ?_
  filter_upwards [small, eventually_ge_atTop 1] with k small pos
  refine Nat.mul_le_mul_left _ ?_
  calc _ ≤ (2 ^ 2) ^ (K * (Nat.log 2 (4 * k) + 1)) := Nat.pow_le_pow_right (by decide) small
    _ = (2 ^ Nat.log 2 (4 * k) * 2) ^ (2 * K) := by rw [← pow_succ, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (4 * k * 2) ^ (2 * K) := Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))) _

theorem polyTime_entryBound (h : LargePrimes p) : PolyTime fun k => entryBound (p k) (4 * k) := by
  have computable := h.computable
  polytime

/-- So the number of tables can be written down in unary. -/
theorem polyTime_tableCount (h : LargePrimes p) : PolyTime fun k => tableCount (4 * k) (entryBound (p k) (4 * k)) := by
  have computable := h.polyTime_entryBound
  exact (BTime.ptime (by polytime) (pbound_of_polyBounded h.polyBounded_tableCount)).polyTime

end LargePrimes
end EquivalenceEncryption
