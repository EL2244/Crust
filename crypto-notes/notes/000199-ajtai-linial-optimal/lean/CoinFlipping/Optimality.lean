import CoinFlipping.Constructions.Committees
import CoinFlipping.Rounds

/-!
# The two bounds meet

Theorem 1.1 and the function of Ajtai and Linial differ by a constant factor in the number of corrupted players. So do
the attacks of Section 10 and the committee protocols, which differ by an additive constant in the number of rounds.
-/

namespace CoinFlipping

open Filter Finset

/-- A coalition raises the probability of a value by at most its influence, which Equation (2.1) bounds. -/
theorem oneRoundIsOptimal : OneRoundIsOptimal := by
  intro η half
  obtain ⟨C, resilient⟩ := ajtaiLinial
  obtain ⟨δ, δ0, room⟩ : ∃ δ > 0, 1 / 2 + δ + δ < 1 - η := ⟨(1 / 2 - η) / 3, by linarith, by linarith⟩
  refine ⟨δ / max C 1, by positivity, ?_⟩
  filter_upwards [resilient δ δ0, eventually_ge_atTop 2] with n ⟨f, balanced, resilient⟩ hn
  refine ⟨f, fun b Q small => ?_⟩
  have n1 : (1 : ℝ) < n := by exact_mod_cast hn
  have log0 := Real.logb_pos one_lt_two n1
  have weak : C * #Q * Real.logb 2 n ^ 2 / n ≤ δ := calc
    _ ≤ max C 1 * (δ / max C 1 * (n / Real.logb 2 n ^ 2)) * Real.logb 2 n ^ 2 / n := by gcongr; exact le_max_left _ _
    _ = δ := by field_simp
  have fair : (unif _).pr (f · = b) ≤ 1 / 2 + δ := by
    have : (unif _).pr (f · = false) = 1 - (unif _).pr (f · = true) := by simp [← Law.pr_not]
    cases b <;> linarith [abs_le.1 balanced]
  linarith [pr_canForce_le (unif _) f Q b, resilient Q]

/-- Theorem 1.3 and Remark 10.6. -/
theorem optimalTolerance : OptimalTolerance := by
  intro η hη half
  obtain ⟨A, attack⟩ := manyRounds η hη
  obtain ⟨C, defense⟩ := committees
  obtain ⟨δ, δ0, room⟩ : ∃ δ > 0, 1 / 2 + δ + δ < 1 - η := ⟨(1 / 2 - η) / 3, by linarith, by linarith⟩
  obtain ⟨L, defense⟩ := defense δ δ0
  refine ⟨δ / max C 1, by positivity, A, fun r hr => ?_⟩
  filter_upwards [tendsto_atTop.1 (tendsto_iterLog r) 1, tendsto_atTop.1 (tendsto_iterLog r) L] with n one large
  obtain ⟨P, -, fair⟩ := defense n r hr large
  refine ⟨⟨P, fun Q σ b small => ?_⟩, attack n r hr one⟩
  have n0 : (0 : ℝ) < n := by linarith [iterLog_le_self r n]
  have : C * #Q * iterLog r n ^ 2 / n ≤ δ := calc
    _ ≤ max C 1 * (δ / max C 1 * n / iterLog r n ^ 2) * iterLog r n ^ 2 / n := by gcongr; exact le_max_left _ _
    _ = δ := by field_simp
  linarith [fair Q σ b]

/-- Elect committees until `log⁽ʳ⁾ n` is a constant. -/
theorem logStarSuffices : LogStarSuffices := by
  intro δ' hδ
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ > 0, δ' = δ + δ := ⟨δ' / 2, half_pos hδ, by ring⟩
  rw [← add_assoc]
  obtain ⟨C, defense⟩ := committees
  obtain ⟨L₀, defense⟩ := defense δ δ0
  obtain ⟨L, hL, L1⟩ : ∃ L, L₀ ≤ L ∧ 1 < L := ⟨max L₀ 2, le_max_left _ _, lt_max_of_lt_right one_lt_two⟩
  refine ⟨δ / (max C 1 * (2 ^ L) ^ 2), by positivity, ?_⟩
  filter_upwards [tendsto_atTop.1 (tendsto_iterLog 1) L] with n start
  obtain ⟨r, hr, large, small⟩ : ∃ r ≥ 1, L ≤ iterLog r n ∧ ¬L ≤ iterLog (r + 1) n := by
    by_contra! h
    have all : ∀ r ≥ 1, L ≤ iterLog r n := Nat.le_induction start h
    linarith [all (logStar n + 1) (by omega), logStar_le_iff.1 (logStar n).le_succ]
  have bounded : iterLog r n ≤ 2 ^ L := le_of_not_ge (mt (le_iterLog_succ (by linarith)).2 small)
  obtain ⟨P, -, fair⟩ := defense n r hr (hL.trans large)
  refine ⟨r, (lt_logStar_iff.2 (L1.trans_le large)).le, P, fun Q σ b few => (fair Q σ b).trans (add_le_add le_rfl ?_)⟩
  have n0 : (0 : ℝ) < n := by linarith [iterLog_le_self r n]
  have := iterLog_nonneg r n
  calc _ ≤ max C 1 * (δ / (max C 1 * (2 ^ L) ^ 2) * n) * (2 ^ L) ^ 2 / n := by gcongr; exact le_max_left _ _
    _ = δ := by field_simp

end CoinFlipping
