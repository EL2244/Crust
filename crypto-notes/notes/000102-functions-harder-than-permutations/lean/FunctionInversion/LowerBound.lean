import FunctionInversion.Statements
import FunctionInversion.Reduction
import FunctionInversion.FewAdmissible

/-!
# Inverting a random function needs `S T ≥ c M log² min(T, M / T)`

An inverter with `S` bits of advice makes about a `2 ^ (-S)` fraction of all functions admissible (Lemma 5.3), and at
most a `2 ^ (-Ω((n / L) log² P))` fraction is admissible (Proposition 5.2). Here `n / L` is of the order of `M / T`, and
`P` is a small power of `min(T, M / T)`.
-/

noncomputable section
namespace FunctionInversion
open Real

variable {M N S T : ℕ} {ε : ℝ}

section
variable [Parameters]

/-- It takes `Ω((n / L) log² P)` bits to make a function admissible. The `n / L + log (1 / η)` bits that the reduction
has spent are at most half of that. -/
theorem le_advice_of_many_admissible [Setting] (large : 96 ≤ η * logb 2 P ^ 2)
    (many : η * 2 ^ (-(S + n / L) : ℝ) ≤ admissibleDensity) : η * logb 2 P ^ 2 * (n / L) / 48 ≤ S := by
  have runs : (P : ℝ) ≤ n / L := (le_div_iff₀ L_pos).2 <| (mul_le_mul_of_nonneg_right P_le_L L_pos.le).trans <|
    (sq (L : ℝ)).ge.trans ((pow_le_pow_right₀ one_le_L (by norm_num)).trans n_large)
  have small : -logb 2 η ≤ P := by
    rw [← logb_inv]
    refine (logb_two_le_self (inv_pos.2 η_pos).le).trans ((inv_le_iff_one_le_mul₀ η_pos).2 ?_)
    linarith only [η_mul_P_large]
  have bits := logb_le_logb_of_le one_lt_two (mul_pos η_pos (by positivity)) (many.trans few_admissible)
  rw [logb_mul η_pos.ne' (by positivity), logb_two_two_rpow, logb_two_two_rpow] at bits
  linarith only [bits, runs, small, mul_le_mul_of_nonneg_right large (P_pos.le.trans runs)]

/-- The trade-off for one choice of the parameters. -/
theorem advice_mul_queries [NeZero M] [NeZero N] {𝒜 : Law (Inverter M N S T)} (pos : 0 < ε) (hη : η = ε ^ 3 / 16)
    (large : 96 ≤ η * logb 2 P ^ 2) (le : M ≤ N) (ge : (N : ℝ) ≤ M / ε) (fits : (L : ℝ) ^ 20 ≤ min (T : ℝ) (M / T))
    (succeeds : ε ≤ success 𝒜 (randomFunction M N)) : η * logb 2 P ^ 2 * M / 240 ≤ S * T := by
  obtain ⟨fits, fits'⟩ := le_min_iff.1 fits
  have T_pos : (0 : ℝ) < T := (pow_pos L_pos _).trans_le fits
  have long : L ^ 20 ≤ T := by exact_mod_cast fits
  have short : L ^ 20 * T ≤ M := by exact_mod_cast (le_div_iff₀ T_pos).1 fits'
  obtain ⟨_, size, -, many⟩ := many_admissible pos hη le ge long short succeeds
  -- Rounding `n` down leaves `n / L ≥ M / (5 T)`.
  have runs : (M : ℝ) ≤ 5 * T * (n / L) := by
    have floor : (L : ℝ) * M ≤ 4 * T * (n + 1) := by
      exact_mod_cast size ▸ (Nat.mul_le_mul_left L le).trans
        (Nat.lt_mul_div_succ _ (Nat.mul_pos four_pos (Nat.cast_pos.1 T_pos))).le
    have four : (4 : ℝ) ≤ n := by
      linarith only [million_le_P, P_le_L, (le_self_pow₀ one_le_L (by norm_num)).trans n_large]
    rw [← mul_div_assoc, le_div_iff₀ L_pos]
    linarith only [floor, mul_le_mul_of_nonneg_left four T_pos.le]
  calc η * logb 2 P ^ 2 * M / 240 ≤ η * logb 2 P ^ 2 * (5 * T * (n / L)) / 240 := by gcongr
    _ = η * logb 2 P ^ 2 * (n / L) / 48 * T := by ring
    _ ≤ S * T := mul_le_mul_of_nonneg_right (le_advice_of_many_admissible large many) T_pos.le

end

/-! ## Choosing the parameters -/

private theorem pow_four_le_two_pow {j : ℕ} (h : 16 ≤ j) : (j : ℝ) ^ 4 ≤ 2 ^ j := by
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j h ih =>
    have large : (16 : ℝ) ≤ j := by exact_mod_cast h
    calc ((j + 1 : ℕ) : ℝ) ^ 4 ≤ (17 / 16 * j : ℝ) ^ 4 := by gcongr; push_cast; linarith only [large]
      _ ≤ 2 ^ (j + 1) := by rw [pow_succ 2]; linarith only [ih, pow_pos (two_pos : (0 : ℝ) < 2) j]

/-- If `X` is large in terms of `ε`, then the largest power of two `P` with `L ^ 20 = P ^ 4800 ≤ X` is sufficiently
large. -/
theorem exists_parameters {X : ℝ} (pos : 0 < ε) (le : ε ≤ 1) (large : 2 ^ (10 ^ 6 / √(ε ^ 3)) ≤ X) :
    ∃ _ : Parameters, η = ε ^ 3 / 16 ∧ 96 ≤ η * logb 2 P ^ 2 ∧ (L : ℝ) ^ 20 ≤ X ∧
      (logb 2 X / 5000) ^ 2 ≤ logb 2 P ^ 2 := by
  have cube_pos := pow_pos pos 3
  have cube_le : ε ^ 3 ≤ 1 := pow_le_one₀ pos.le le
  have X_pos : 0 < X := lt_of_lt_of_le (by positivity) large
  have bits := (le_logb_iff_rpow_le one_lt_two X_pos).2 large
  have million : 10 ^ 6 ≤ logb 2 X :=
    (le_div_self (by norm_num) (sqrt_pos.2 cube_pos) (sqrt_le_one.2 cube_le)).trans bits
  -- Take `P = 2 ^ j`.
  obtain ⟨j, lower, upper⟩ : ∃ j : ℕ, logb 2 X / 5000 ≤ j ∧ j ≤ logb 2 X / 4800 :=
    ⟨⌊logb 2 X / 4800⌋₊, by linarith only [million, Nat.lt_floor_add_one (logb 2 X / 4800)],
      Nat.floor_le (by linarith only [million])⟩
  have square := pow_le_pow_left₀ (by linarith only [million]) lower 2
  have j_large : 2500 ≤ ε ^ 3 / 16 * j ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) bits 2
    rw [div_pow, sq_sqrt cube_pos.le, div_le_iff₀ cube_pos] at h
    linarith only [h, mul_le_mul_of_nonneg_left square cube_pos.le]
  have power := pow_four_le_two_pow (j := j) (by exact_mod_cast (by linarith only [million, lower] : (16 : ℝ) ≤ j))
  obtain ⟨_, hη, hP⟩ : ∃ _ : Parameters, η = ε ^ 3 / 16 ∧ P = 2 ^ j := by
    refine ⟨⟨ε ^ 3 / 16, 2 ^ j, by positivity, by linarith only [cube_le], ?_⟩, rfl, rfl⟩
    push_cast
    linarith only [pow_le_pow_left₀ (by norm_num) j_large 2, mul_le_mul_of_nonneg_left power (sq_nonneg (ε ^ 3 / 16))]
  have log_P : logb 2 P = j := by rw [hP, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]
  refine ⟨inferInstance, hη, by rw [hη, log_P]; linarith only [j_large], ?_, log_P ▸ square⟩
  rw [← logb_le_logb one_lt_two (pow_pos L_pos _) X_pos, cast_L, logb_pow, logb_pow, log_P]
  push_cast
  linarith only [upper]

/-! ## The theorem -/

/-- **Theorem 1.2**, with `c = 10⁻¹¹ ε³` and `C = 2 ^ (10⁶ ε ^ (-3/2))`. -/
theorem explicit_constants : ExplicitConstants := by
  intro ε pos ε_le M N S T _ _ le ge long short 𝒜 succeeds
  have C_pos : (0 : ℝ) < 2 ^ (10 ^ 6 / √(ε ^ 3)) := by positivity
  obtain ⟨_, hη, large, fits, log⟩ := exists_parameters pos ε_le
    (le_min long ((le_div_comm₀ (C_pos.trans_le long) C_pos).1 short))
  refine le_trans ?_ (advice_mul_queries pos hη large le ge fits succeeds)
  have scale : 0 ≤ ε ^ 3 * M := by positivity
  rw [hη]
  linarith only [mul_le_mul_of_nonneg_left log scale, mul_nonneg scale (sq_nonneg (logb 2 P))]

/-- **Theorem 1.2.** -/
theorem function_lower_bound : FunctionLowerBound := fun ε pos le =>
  ⟨_, by positivity, _, by positivity, explicit_constants ε pos le⟩

end FunctionInversion
