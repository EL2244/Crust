import QuantumMerkle.Asymptotics
import QuantumMerkle.Security.Bounds
import QuantumMerkle.Time.Parties

/-! # The quadratic gap (Theorem 1.1, Corollary 6.4 and Remark 6.5)

Take `t` copies of Construction 3.2, with the largest `ℓ` that fits the budget, and write everything in bits. -/

namespace QuantumMerkle
open Filter
open Real (logb)

/-- Corollary 6.4 for any programs that run the construction, however they are told the number of copies. -/
theorem exists_protocol : ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ^ 2 ≤ n →
    ∀ {π : Programs} {c : ℕ} {parameters : List ℕ}, π.RunWithin c parameters n t → ∀ C ≥ c,
      ∃ (b : ℕ) (L : Lengths) (P : BitProtocol b L),
        (logb 2 n ^ 2 ≤ b ∧ b ≤ logb 2 n ^ 3) ∧
        π.Run parameters P n (n * n.log2 ^ C) ∧
        P.error ≤ 48 * t ^ 2 * logb 2 n ^ 7 / n ∧
        ∀ T ≥ n, P.Secure T ((2 ^ 21 * t * logb 2 n ^ 7 * T / n ^ 2) ^ t) := by
  filter_upwards [eventually_fillsBudget] with n fills t pos few π c parameters runs C le
  obtain ⟨large, keyLength, errorBound, advantageBound⟩ := fills t pos few
  obtain ⟨S, L, query, first, memory, second, run⟩ := runs large
  obtain ⟨error, secure⟩ := copies_bounds _ large S t pos
  have : Nonempty (Fin t) := ⟨⟨0, pos⟩⟩
  refine ⟨_, L, (S.protocol.copies t).written query first memory second, keyLength, ?_, ?_, fun T enough => ?_⟩
  · exact run.mono le_rfl (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (large.trans labelBits_le_log2)) le))
  · exact (Protocol.error_written ..).trans_le (error.trans errorBound)
  · exact ((secure T).written query first memory second).mono
      (pow_le_pow_left₀ (by positivity) (advantageBound T enough) t)

/-- **Theorem 1.1.** -/
theorem quadratic_gap : QuadraticGap := by
  obtain ⟨π, c, runs⟩ := exists_programs_one
  obtain ⟨C, time, big⟩ : ∃ C ≥ c, (2 ^ 21 : ℝ) ≤ C := ⟨c + 2 ^ 21, by omega, by norm_num⟩
  refine ⟨π, C, ?_⟩
  filter_upwards [exists_protocol, eventually_ge_atTop 1] with n protocol pos
  obtain ⟨b, L, P, keyLength, run, error, secure⟩ := protocol 1 le_rfl pos (runs n) C time
  have := Real.logb_two_natCast_nonneg n
  simp only [Nat.cast_one, one_pow, mul_one, pow_one] at error secure
  exact ⟨b, L, P, keyLength, run, error.trans (by gcongr; linarith), fun T le => (secure T le).mono (by gcongr)⟩

/-- **Corollary 6.4.** -/
theorem repeated_gap : RepeatedGap := by
  obtain ⟨π, c, runs⟩ := exists_programs_any
  obtain ⟨C, time, big⟩ : ∃ C ≥ c, (2 ^ 21 : ℝ) ≤ C := ⟨c + 2 ^ 21, by omega, by norm_num⟩
  refine ⟨π, C, ?_⟩
  filter_upwards [exists_protocol] with n protocol t pos few
  obtain ⟨b, L, P, keyLength, run, error, secure⟩ := protocol t pos few (runs n t pos) C time
  have := Real.logb_two_natCast_nonneg n
  exact ⟨b, L, P, keyLength, run, error.trans (by gcongr; linarith), fun T le => (secure T le).mono (by gcongr)⟩

/-- **Remark 6.5**, with `(⌊log n⌋ + 1)²` copies. -/
theorem negligible_advantage : NegligibleAdvantage := by
  obtain ⟨π, c, runs⟩ := exists_programs_log_sq
  obtain ⟨C, time, big⟩ : ∃ C ≥ c, (2 ^ 24 : ℝ) ≤ C := ⟨c + 2 ^ 24, by omega, by norm_num⟩
  have C0 : (0 : ℝ) < C := by linarith
  refine ⟨π, C, Nat.cast_pos.1 C0, ?_⟩
  have grows : ∀ᶠ n : ℕ in atTop, ((n.log2 + 1) ^ 2) ^ 2 ≤ n ∧ 1 ≤ logb 2 n ∧ C * logb 2 n ^ 9 ≤ n := by growth
  filter_upwards [exists_protocol, grows] with n protocol ⟨few, one, room⟩
  obtain ⟨b, L, P, keyLength, run, error, secure⟩ := protocol _ (Nat.one_le_pow _ _ n.log2.succ_pos) few (runs n) C time
  have lower : logb 2 n ^ 2 ≤ ((n.log2 + 1) ^ 2 : ℕ) := by
    push_cast
    exact pow_le_pow_left₀ (Real.logb_two_natCast_nonneg n) (Real.logb_lt_log2_add_one n).le 2
  have upper : ((n.log2 + 1) ^ 2 : ℕ) ≤ (2 * logb 2 n) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.log2_le_logb n]) 2
  generalize (n.log2 + 1) ^ 2 = t at error secure lower upper
  have log0 : 0 < logb 2 n := by linarith
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) room
  refine ⟨b, L, P, keyLength, run, error.trans ?_, fun T le => ((secure _ (le_max_right T n)).of_le (le_max_left T n)).mono ?_⟩
  · calc _ ≤ 48 * ((2 * logb 2 n) ^ 2) ^ 2 * logb 2 n ^ 7 / n := by gcongr
      _ = 768 * logb 2 n ^ 11 / n := by ring
      _ ≤ _ := by gcongr; linarith
  have queries : ((max T n : ℕ) : ℝ) ≤ n ^ 2 / (C * logb 2 n ^ 9) := by
    rw [Nat.cast_max]
    exact max_le le ((le_div_iff₀ (by positivity)).2 (sq (n : ℝ) ▸ mul_le_mul_of_nonneg_left room n0.le))
  have half : 2 ^ 21 * t * logb 2 n ^ 7 * (max T n : ℕ) / n ^ 2 ≤ 2⁻¹ :=
    calc _ ≤ 2 ^ 21 * (2 * logb 2 n) ^ 2 * logb 2 n ^ 7 * (n ^ 2 / (C * logb 2 n ^ 9)) / n ^ 2 := by gcongr
      _ = 2 ^ 23 / C := by field_simp
      _ ≤ _ := (div_le_iff₀ C0).2 (by linarith)
  calc _ ≤ (2⁻¹ : ℝ) ^ t := pow_le_pow_left₀ (by positivity) half t
    _ = 2 ^ (-t : ℝ) := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
    _ ≤ 2 ^ (logb 2 n * -logb 2 n) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = _ := by rw [Real.rpow_mul zero_le_two, Real.two_rpow_logb n0]

/-- **The third row of Table 1.** -/
theorem concrete_size : ConcreteSize := by
  have k : leaves 71 = 512 := by
    have := depth_le_iff (ℓ := 71) (d := 9)
    have := depth_le_iff (ℓ := 71) (d := 8)
    rw [leaves, show depth 71 = 9 by omega]
    rfl
  obtain ⟨π, C, cost⟩ := construction_cost
  obtain ⟨S, L, query, first, memory, second, run⟩ := cost 71 (by norm_num)
  refine ⟨⟨π, _, S, L, query, first, memory, second, run.mono (by rw [k]; norm_num) le_rfl⟩, fun S => ?_⟩
  obtain ⟨error, secure⟩ := construction_bounds 71 (by norm_num) S
  exact ⟨error.trans (by rw [k]; norm_num), (secure _).mono (by rw [k]; norm_num)⟩

end QuantumMerkle
