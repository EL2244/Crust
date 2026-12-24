import SparseSearchToDecision.Parameters.Hardness

/-!
# Quasi-polynomial time (Remark 9.3)

Any choice with `b ^ (L / 2) ≥ n ^ t` gives the bound of part (a) of the theorems. The choice `b = 2`, `L = 4 t log n`
loses only a factor `O(log⁴ n)` in the samples.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

variable {t : ℕ} {σ : ℝ}

private theorem eventually_polylog_le (C : ℕ) : ∀ᶠ n in atTop, C * Nat.log 2 n ^ 4 ≤ n ^ 1 := by growth

private theorem eventually_sparse (C : ℕ) {L : ℕ → ℕ} (short : Shared.ExponentAtMost L 0) (below : σ < t / 2) :
    ∀ᶠ n in atTop, C * L n ^ (t + 2) * power n σ ^ 2 ≤ n ^ t := by
  have samples : Shared.ExponentAtMost (power · σ) σ := fun δ pos => (eventually_ge_atTop 1).mono fun n one_le =>
    (power_le n σ).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one_le) (by linarith))
  have total := ((short.pow_small (t + 2)).const_mul C).mul (samples.pow 2)
  filter_upwards [total.eventually_le (β := t) (by push_cast; linarith)] with n le
  exact_mod_cast le

private theorem two_rpow_log_le {n : ℕ} (two : 2 ≤ n) (t : ℕ) :
    ((2 : ℕ) : ℝ) ^ (-((4 * (t * Nat.log 2 n) : ℕ) : ℝ) / 2) ≤ (n : ℝ) ^ (-t : ℝ) := by
  have log_pos := Nat.log_pos one_lt_two two
  have le : n ^ t ≤ (2 ^ (t * Nat.log 2 n)) ^ 2 :=
    calc n ^ t ≤ (2 ^ (2 * Nat.log 2 n)) ^ t :=
          Nat.pow_le_pow_left ((Nat.lt_pow_succ_log_self one_lt_two n).le.trans
            (Nat.pow_le_pow_right two_pos (by omega))) t
      _ = _ := by ring
  rw [two_rpow_neg_half, Real.rpow_neg n.cast_nonneg, Real.rpow_natCast, one_div, inv_pow]
  exact inv_anti₀ (pow_pos (Nat.cast_pos.2 (by omega)) t) (mod_cast le)

/-- A loss of `O(log⁴ n)` in the samples, at a cost of `n ^ O(log n)` in the size. Covers with three or more tuples
contribute only `o(n ^ (2σ - t))`. -/
theorem pseudorandom_of_rulesOut_log (k C : ℕ) (one_le : 1 ≤ σ) (below : σ < t / 2) (noise : ℝ) :
    ∃ C' : ℕ, 0 < C' ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (s : ℕ) (P : Predicate k),
      RulesOut .distinct P t C n (power n σ) noise (C' * Nat.log 2 n ^ 4) ((s + 1) * n ^ (C' * Nat.log 2 n)) →
      PseudorandomGiven (planted (distinctTuples n (power n σ) k) P) s (C' * (n : ℝ) ^ (2 * σ - t)) := by
  have three := three_le_of_exponent one_le below
  obtain ⟨C', le⟩ := exists_nat_ge
    (max (C * (2 + noise) * (4 * t) ^ 3 : ℝ) (max (C * (4 * t) : ℝ) (2 + coverConstant k t * 2 ^ (t - 2))))
  simp only [max_le_iff] at le
  obtain ⟨for_samples, for_size, for_advantage⟩ := le
  have short := (Shared.ExponentAtMost.id.log.const_mul t).const_mul 4
  have rate := coverRate_le_rpow k (Nat.le_of_succ_le three) σ ((2 * σ - t) / 3) (short.add_const le_rfl 1)
    (by linarith)
  have pos : (0 : ℝ) < C' := by
    linarith [mul_nonneg (coverConstant_nonneg k t) (pow_nonneg (zero_le_two (α := ℝ)) (t - 2))]
  refine ⟨C', Nat.cast_pos.1 pos, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 2, eventually_ge_atTop (2 * k ^ 2),
    eventually_sparse C short below, rate] with n C_le two large sparse rate _ s P rulesOut
  have triples := pow_le_pow_left₀ (coverRate_nonneg ..) rate 3
  rw [← Real.rpow_mul_natCast n.cast_nonneg, Nat.cast_ofNat, div_mul_cancel₀ _ three_ne_zero] at triples
  have log_pos := Nat.log_pos one_lt_two two
  have affordable : Affordable C t n (power n σ) 2 (4 * (t * Nat.log 2 n)) noise (C' * Nat.log 2 n ^ 4) := by
    refine ⟨⟨C_le, (NeZero.pos n).trans_le (le_power one_le n), by positivity, le_rfl, two, sparse⟩, ?_⟩
    push_cast
    linarith [mul_le_mul_of_nonneg_right for_samples (pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)) 4)]
  have size : n ^ (C * (4 * (t * Nat.log 2 n))) ≤ n ^ (C' * Nat.log 2 n) := by
    refine Nat.pow_le_pow_right (NeZero.pos n) ?_
    linarith [Nat.mul_le_mul_right (Nat.log 2 n) (show C * (4 * t) ≤ C' from mod_cast for_size)]
  refine pseudorandomGiven_planted_iff.2 fun D circuit => ?_
  have weak := rulesOut _ _ s D affordable (Nat.mul_le_mul_left _ size) circuit
  have covers := pr_hasCover_le (t := t) (m := power n σ) .distinct (by omega) large
  have ratio := power_sq_div_le (NeZero.pos n) σ t
  have pairs : coverRate k t n (power n σ) 2 ^ 2 ≤ coverConstant k t * 2 ^ (t - 2) * (n : ℝ) ^ (2 * σ - t) := by
    rw [coverRate_sq, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ratio (mul_nonneg (coverConstant_nonneg k t) (by positivity))
  refine (weak.advantage_le (two_rpow_log_le two t)).trans ?_
  rw [pr_single_cover_distinct (by omega) large]
  linarith [(pr_hasCover_le_add _ 2).trans (add_le_add (covers 2 2) (covers 3 (4 * (t * Nat.log 2 n) + 1))),
    mul_le_mul_of_nonneg_right for_advantage (Real.rpow_nonneg n.cast_nonneg (2 * σ - t))]

theorem sparse_lpn_quasi_polynomial : SparseLpnQuasiPolynomial := by
  intro k σ η₀ one_le below lt_half
  obtain ⟨C, rulesOut⟩ := rulesOut_of_keyHidden (three_le_of_exponent one_le below) 1
  obtain ⟨C', -, pseudorandom⟩ := pseudorandom_of_rulesOut_log k C one_le below ((1 - 2 * η₀) ^ 2)⁻¹
  refine ⟨C', ?_⟩
  filter_upwards [pseudorandom, eventually_polylog_le C', eventually_ge_atTop 5]
    with n pseudorandom few large _ s η nonneg le hidden
  rw [mul_comm C', mul_assoc] at hidden
  have bias_pos : 0 < 1 - 2 * η₀ := by linarith
  exact pseudorandom s _ (rulesOut hidden large (le_power one_le n) le_rfl (Nat.mul_le_mul_left _ few) nonneg
    (by linarith) (inv_anti₀ (pow_pos bias_pos 2) (pow_le_pow_left₀ bias_pos.le (by linarith) 2)))

theorem local_functions_quasi_polynomial : LocalFunctionsQuasiPolynomial := by
  intro k t P σ resilient one_le below
  obtain ⟨C, rulesOut⟩ := rulesOut_of_oneWay (three_le_of_exponent one_le below) resilient 1
  obtain ⟨C', pos, pseudorandom⟩ := pseudorandom_of_rulesOut_log k C one_le below 0
  refine ⟨C', pos, ?_⟩
  filter_upwards [pseudorandom, eventually_polylog_le C', eventually_ge_atTop 5]
    with n pseudorandom few large _ s oneWay
  have samples : C' * power n σ * Nat.log 2 n ^ 4 = power n σ * (C' * Nat.log 2 n ^ 4) := by ring
  exact pseudorandom s _ (rulesOut oneWay large (le_power one_le n) samples.ge
    (samples.trans_le (Nat.mul_le_mul_left _ few)) le_rfl)

end SparseSearchToDecision
