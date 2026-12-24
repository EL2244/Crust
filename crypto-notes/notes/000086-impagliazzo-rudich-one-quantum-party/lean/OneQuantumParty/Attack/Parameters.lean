import OneQuantumParty.Statements
import OneQuantumParty.Decoys.Reading

/-!
# Eve's parameters (Sections 5 and 10.4)

Each source of error has to be about `γ ≈ δ / n` in each phase. This determines the parameters one after another, in the
order of the table in Section 5.
-/

noncomputable section
namespace OneQuantumParty
open Real

/-- Parameters for a protocol with `n` queries to an oracle with `range` values. -/
structure Parameters (n range : ℕ) where
  /-- The unit of error. -/
  γ : ℝ
  /-- The number of decoys in each phase. -/
  J : ℕ
  /-- The threshold for reading without decoys. -/
  p : ℝ
  /-- The threshold for reading with decoys. -/
  q : ℝ
  /-- The number of Eve's queries. -/
  T : ℕ
  n_pos : 1 ≤ n
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  q_pos : 0 < q
  q_le_p : q ≤ p
  /-- The parties' queries preserve the picture. -/
  unpredictable : n * q ≤ γ ^ 2
  /-- Little dependence is left after the decoys. -/
  enough_decoys : n * entropyRate n T range + 1 ≤ 2 * γ ^ 2 * (J + 1)
  /-- The parties do not notice the decoys. -/
  unnoticed : n * (J * p) ≤ γ ^ 2
  /-- Queries without decoys are safe. -/
  surprising : n ^ 2 * q ≤ γ ^ 4 * p
  /-- Eve rarely runs out of queries. -/
  enough_queries : 1 ≤ γ * q * T

/-- The logarithm of Eve's budget is of the order of log(n |Σ| / δ). This is why the choice is not circular. -/
theorem log_budget_le {n range δ T : ℝ} (hn : 1 ≤ n) (hr : 2 ≤ range) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    (two : 2 ≤ n * range / δ) (le : T ≤ 10 ^ 13 * (n ^ 13 / δ ^ 9 * log (n * range / δ))) :
    log (T * range) ≤ 58 * log (n * range / δ) := by
  have powers : n ^ 13 / δ ^ 9 * range ≤ (n * range / δ) ^ 13 := by
    rw [div_pow, mul_pow, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) (by positivity)) (by positivity)
      (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))
  generalize n * range / δ = z at *
  have constant : (10 : ℝ) ^ 13 ≤ z ^ 44 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two two 44)
  have log_le : log z ≤ z := log_le_self (by linarith)
  have log_pos : 0 < log z := log_pos (by linarith)
  have : T * range ≤ z ^ 58 :=
    calc T * range ≤ 10 ^ 13 * (n ^ 13 / δ ^ 9 * log z) * range := by gcongr
      _ = 10 ^ 13 * (n ^ 13 / δ ^ 9 * range) * log z := by ring
      _ ≤ z ^ 44 * z ^ 13 * z := by gcongr
      _ = z ^ 58 := by ring
  simpa using log_le_log (by positivity) this

/-- In the same way, the logarithm of the budget in Theorem 1.2 is of the order of log(2 n / δ). -/
theorem log_two_mul_budget_le {n δ T : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T) (two : 2 ≤ 2 * n / δ)
    (le : T ≤ 10 ^ 13 * (n ^ 13 / δ ^ 9 * (2 * n * log (2 * n / δ)))) : log (2 * T) ≤ 58 * log (2 * n / δ) := by
  have powers : n ^ 13 / δ ^ 9 * (2 * n) ≤ (2 * n / δ) ^ 14 / 2 ^ 13 :=
    calc _ = (2 * n) ^ 14 / δ ^ 9 / 2 ^ 13 := by ring
      _ ≤ _ := by
        rw [div_pow]
        gcongr (2 * n) ^ 14 / ?_ / 2 ^ 13
        exact pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  rw [← mul_assoc (_ / _)] at le
  generalize 2 * n / δ = z at *
  have constant : (2 * 10 ^ 13 / 2 ^ 13 : ℝ) ≤ z ^ 43 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two two 43)
  have log_le : log z ≤ z := log_le_self (by linarith)
  have log_pos : 0 < log z := log_pos (by linarith)
  have : 2 * T ≤ z ^ 58 :=
    calc 2 * T ≤ 2 * (10 ^ 13 * (z ^ 14 / 2 ^ 13 * log z)) := by gcongr; exact le.trans (by gcongr)
      _ = 2 * 10 ^ 13 / 2 ^ 13 * z ^ 14 * log z := by ring
      _ ≤ z ^ 43 * z ^ 14 * z := by gcongr
      _ = z ^ 58 := by ring
  simpa using log_le_log (by positivity) this

/-- The constant in Theorem 1.1. No effort has gone into making it small. -/
@[irreducible] def attackConstant : ℕ := 10 ^ 13

/-- For a total error of `δ`, Eve needs O(n¹³ δ⁻⁹ Λ) queries, if within that budget a query adds O(Λ) to the entropy of
Alice's side per unit of influence. -/
theorem exists_parameters_of_rate {n range : ℕ} {δ Λ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (half : 1 / 2 ≤ Λ)
    (rate : ∀ T : ℕ, (0 : ℝ) < T → T ≤ 10 ^ 13 * (n ^ 13 / δ ^ 9 * Λ) → entropyRate n T range ≤ 58 * Λ) :
    ∃ a : Parameters n range, 17 * a.γ * n = δ ∧ a.T ≤ attackConstant * (n ^ 13 / δ ^ 9 * Λ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [attackConstant]
  obtain ⟨γ, hγ, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ 17 * γ * n = δ := ⟨δ / (17 * n), by positivity, by field_simp⟩
  have γ1 : γ ≤ 1 := by nlinarith
  -- The rows of the table.
  let J : ℝ := 30 * n * Λ / γ ^ 2
  let p : ℝ := γ ^ 2 / (n * J)
  let q : ℝ := γ ^ 4 * p / n ^ 2
  let T : ℝ := 1 / (γ * q)
  have J1 : 1 ≤ J := (one_le_div (by positivity)).2 (by nlinarith)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have np : n * p ≤ γ ^ 2 :=
    (by simp only [p]; field_simp : n * p = γ ^ 2 / J).trans_le (div_le_self (by positivity) J1)
  have qp : q ≤ p := (div_le_self (by positivity) (one_le_pow₀ hn')).trans
    (mul_le_of_le_one_left hp.le (pow_le_one₀ hγ.le γ1))
  have T1 : 1 ≤ T := (one_le_div (by positivity)).2 (mul_le_one₀ γ1 hq.le
    (qp.trans ((le_mul_of_one_le_left hp.le hn').trans (np.trans (pow_le_one₀ hγ.le γ1)))))
  have budget : (⌈T⌉₊ : ℝ) ≤ 10 ^ 13 * (n ^ 13 / (17 * γ * n) ^ 9 * Λ) := by
    have : n ^ 13 / (17 * γ * n) ^ 9 * Λ = T / (30 * 17 ^ 9) := by simp only [T, q, p, J]; field_simp
    rw [this]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans T1)]
  refine ⟨{ γ, p, q, J := ⌊J⌋₊, T := ⌈T⌉₊, n_pos := hn, γ_pos := hγ, γ_le_one := γ1, q_pos := hq, q_le_p := qp
            unpredictable := le_trans (by gcongr) np
            enough_decoys := ?_, unnoticed := ?_, surprising := ?_, enough_queries := ?_ },
    rfl, by exact_mod_cast budget⟩
  · calc n * entropyRate n ⌈T⌉₊ range + 1 ≤ n * (58 * Λ) + 2 * (1 * (1 / 2)) := by
          gcongr
          exacts [rate _ (by linarith [Nat.le_ceil T]) budget, by norm_num]
      _ ≤ n * (58 * Λ) + 2 * (n * Λ) := by gcongr
      _ = 2 * γ ^ 2 * J := by simp only [J]; field_simp; ring
      _ ≤ _ := by gcongr; exact (Nat.lt_floor_add_one J).le
  · calc n * (⌊J⌋₊ * p) ≤ n * (J * p) := by gcongr; exact Nat.floor_le (by linarith)
      _ = γ ^ 2 := by simp only [p]; field_simp
  · exact le_of_eq (by simp only [q]; field_simp)
  · calc 1 = γ * q * T := by simp only [T]; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil T

/-- Eve needs O(n¹³ δ⁻⁹ log(n |Σ| / δ)) queries. -/
theorem exists_parameters {n range : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hr : 2 ≤ range) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ a : Parameters n range, 17 * a.γ * n = δ ∧ a.T ≤ attackConstant * queryBound n range δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (2 : ℝ) ≤ range := by exact_mod_cast hr
  have two : 2 ≤ n * range / δ := by rw [le_div_iff₀ hδ]; nlinarith
  exact exists_parameters_of_rate hn hδ hδ1 (by linarith [log_two_gt_d9, log_le_log two_pos two]) fun T hT le =>
    (min_le_left _ _).trans (log_budget_le hn' hr' hδ hδ1 hT two le)

/-- Whatever the range is, O(n¹⁴ δ⁻⁹ log(2 n / δ)) queries are enough. -/
theorem exists_parameters_any_range {n range : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ a : Parameters n range, 17 * a.γ * n = δ ∧ a.T ≤ 2 * attackConstant * anyRangeBound n δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have two : 2 ≤ 2 * n / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have half : 1 / 2 ≤ log (2 * n / δ) := by linarith [log_two_gt_d9, log_le_log two_pos two]
  obtain ⟨a, total, budget⟩ := exists_parameters_of_rate (range := range) (Λ := 2 * n * log (2 * n / δ)) hn hδ hδ1
    (by nlinarith) fun T hT le => (min_le_right _ _).trans <|
      calc (n + 1) * log (2 * T) ≤ (2 * n) * (58 * log (2 * n / δ)) :=
            (mul_le_mul_of_nonneg_left (log_two_mul_budget_le hn' hδ hδ1 hT two le) (by positivity)).trans
              (by gcongr; linarith)
        _ = _ := by ring
  exact ⟨a, total, budget.trans_eq (by rw [anyRangeBound]; ring)⟩

end OneQuantumParty
