import RingLPN.Many.Attempt

/-! # Theorem 1.1

The squared lengths `V k` of the fingerprints lie between `n ^ (-2 c - 4)` and `1`. With about `log n` parts, they grow by only a
constant factor at some level. With a large constant number of parts, they grow by only a small power of `n`. -/

noncomputable section
namespace RingLPN
open Complexity Cryptography Filter Real

/-- Proposition 6.1, as a reduction. -/
theorem Many.searchToDecision {c B : ℕ} {most loss : ℕ → ℝ} (K : ℕ → ℕ)
    (sizes : ∀ᶠ n : ℕ in atTop, 3 ≤ K n ∧ K n ≤ lg n ^ 2 ∧ 4000 * most n ≤ n) (room : ∀ᶠ n in atTop, K n ≤ loss n)
    (level : ∀ᶠ n : ℕ in atTop, ∃ ρ ≥ 1, (n : ℝ) ^ (2 * c + 4) ≤ ρ ^ (K n - 2) ∧ ρ * (most n / K n) ^ 2 ≤ B * n * log n) :
    ∃ k : ℕ, SearchToDecision c (fun n => lg n ^ 2) most loss fun n _ => n ^ k := by
  refine ⟨216 * B + 1 + (4 * c + 10 + (4 * c + 10 + c)), searchToDecision_of_attempt (succeeds (B := B) (K := K) ?_)
    (implementable _ _) (by ptime) (by ptime) (by ptime) ?_ ?_ room⟩
  · filter_upwards [sizes, level] with n sizes level using ⟨sizes.1, sizes.2.1, level⟩
  · filter_upwards [(eventually_ge_atTop 8).primes] with n eight ℓ hℓ
    have le : budget c n + 1 ≤ n ^ (4 * c + 10) :=
      calc budget c n = 3 * n ^ (4 * c + 9) := by rw [budget]; ring
        _ < n * n ^ (4 * c + 9) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos n.2.pos)
        _ = n ^ (4 * c + 10) := by ring
    refine ⟨eight.trans (Nat.le_self_pow (by omega) n.val), ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [pow_add n.val (216 * B + 1), pow_add n.val (4 * c + 10), pow_add n.val (4 * c + 10)]
    gcongr
    omega
  · filter_upwards [sizes, show ∀ᶠ n : ℕ in atTop, 1 ≤ lg n ^ 2 ∧ lg n ^ 2 ≤ n by growth] with n ⟨three, few, small⟩ logs
    exact ⟨by omega, by exact_mod_cast few.trans logs.2, logs.1, small⟩

/-- **Remark 6.2.** Take `K = ⌊log n⌋` and a constant `ρ`. -/
theorem wider_range : WiderRange := fun c => by
  refine Many.searchToDecision (B := 4 ^ (2 * c + 4) * (8 * c ^ 2)) (fun n => ⌊lg n⌋₊) (by growth) ?_ ?_
  · filter_upwards [show ∀ᶠ n : ℕ in atTop, 1 ≤ lg n by growth] with n h using Nat.floor_le (by linarith)
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 6 ≤ lg n by growth, eventually_gt_atTop 0] with n six pos
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have floor := Nat.lt_floor_add_one (lg n)
  have large : 6 ≤ ⌊lg n⌋₊ := Nat.le_floor (by exact_mod_cast six)
  refine ⟨4 ^ (2 * c + 4), one_le_pow₀ (by norm_num), ?_, ?_⟩
  · rw [pow_right_comm]
    gcongr
    calc (n : ℝ) ≤ 2 ^ (⌊lg n⌋₊ + 1) := (logb_le_iff_le_pow one_lt_two n0).1 (by push_cast; exact floor.le)
      _ ≤ 2 ^ (2 * (⌊lg n⌋₊ - 2)) := pow_le_pow_right₀ one_le_two (by omega)
      _ = 4 ^ (⌊lg n⌋₊ - 2) := by rw [pow_mul]; norm_num
  · have lg0 : 0 < lg n := by linarith
    have cube : (lg n ^ (3 / 2 : ℝ)) ^ 2 = lg n ^ 3 := by rw [← rpow_natCast, ← rpow_mul lg0.le, ← rpow_natCast]; norm_num
    have base : lg n ≤ 2 * log n := by
      rw [lg, logb, div_le_iff₀ (log_pos one_lt_two)]
      nlinarith [log_two_gt_d9, log_natCast_nonneg n]
    calc _ ≤ 4 ^ (2 * c + 4) * (c * √n * lg n ^ (3 / 2 : ℝ) / (lg n / 2)) ^ 2 := by gcongr; linarith
      _ = 4 ^ (2 * c + 4) * (4 * c ^ 2) * n * lg n := by
        rw [div_pow, mul_pow, mul_pow, cube, sq_sqrt n0.le]
        field_simp
        ring
      _ ≤ 4 ^ (2 * c + 4) * (4 * c ^ 2) * n * (2 * log n) := by gcongr
      _ = _ := by push_cast; ring

/-- **Theorem 1.1(a).** -/
theorem logarithmic_loss : LogarithmicLoss := fun c => by
  obtain ⟨k, W, efficient, recovers⟩ := wider_range c
  refine ⟨k, W, efficient, ?_⟩
  filter_upwards [recovers, (by growth : ∀ᶠ n : ℕ in atTop, 1 ≤ lg n ^ (3 / 2 : ℝ)).primes] with n recovers one
  exact fun ℓ w v D hℓ hleast hmost =>
    recovers ℓ w v D hℓ hleast (hmost.trans (le_mul_of_one_le_right (by positivity) one))

/-- **Theorem 1.1(b).** Take a constant `K` and `ρ = n ^ (2 η)`. -/
theorem constant_loss : ConstantLoss := fun c η hη => by
  have ceil : c + 2 ≤ ⌈(c + 2) / η⌉₊ * η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have pos : 0 < ⌈(c + 2) / η⌉₊ := Nat.ceil_pos.2 (by positivity)
  generalize ⌈(c + 2) / η⌉₊ = m at *
  refine Many.searchToDecision (B := 1) (fun _ => 2 + m) ((Eventually.of_forall fun _ => by omega).and (by growth))
    (.of_forall fun _ => by simp) ?_
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 1 ≤ log n by growth, eventually_ge_atTop 1] with n logs one
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast one
  have n0 : (0 : ℝ) < n := by linarith
  refine ⟨(n : ℝ) ^ (2 * η), one_le_rpow n1 (by positivity), ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul n0.le, Nat.add_sub_cancel_left]
    exact rpow_le_rpow_of_exponent_le n1 (by push_cast; linarith)
  · calc _ ≤ (n : ℝ) ^ (2 * η) * ((n : ℝ) ^ (1 / 2 - η) / 1) ^ 2 := by gcongr; exact_mod_cast (by omega)
      _ = n := by rw [div_one, sq, ← rpow_add n0, ← rpow_add n0, show 2 * η + (1 / 2 - η + (1 / 2 - η)) = 1 by ring, rpow_one]
      _ ≤ _ := by simpa using le_mul_of_one_le_right n0.le logs

end RingLPN
