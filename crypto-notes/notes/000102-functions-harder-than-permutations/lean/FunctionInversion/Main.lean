import FunctionInversion.LowerBound
import FunctionInversion.Permutations.UpperBound
import FunctionInversion.Permutations.LowerBound

/-!
# Random functions are harder to invert than permutations

When `T` and `N / T` are both powers of `N`, Theorem 1.2 gives `S T = Ω(N log² N)` for a random function. The walk along
the cycles inverts every permutation with `S T = O(N log N)`, so the two differ by a logarithm.
-/

namespace FunctionInversion
open Real

/-- **Inverting a random function requires `S T = Ω(N log² N)`,** since `min(T, N / T) ≥ N ^ δ` in Theorem 1.2. -/
theorem random_functions_need_log_squared : RandomFunctionsNeedLogSquared := by
  intro ε δ ε_pos δ_pos
  obtain ⟨c, c_pos, C, C_pos, tradeOff⟩ := function_lower_bound (min ε 1) (lt_min ε_pos one_pos) (min_le_right _ _)
  obtain ⟨N₀, large⟩ := exists_forall_le_rpow C δ_pos
  refine ⟨c * δ ^ 2, by positivity, N₀, fun N S T _ hN le_T T_le 𝒜 successful => ?_⟩
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have T_pos : (0 : ℝ) < T := (rpow_pos_of_pos N_pos δ).trans_le le_T
  have le_ratio : (N : ℝ) ^ δ ≤ N / T := (le_div_iff₀ T_pos).2 (rpow_mul_le_of_le_rpow_one_sub N_pos T_le)
  have log_nonneg : 0 ≤ logb 2 N := logb_nonneg one_lt_two (Nat.one_le_cast.2 (NeZero.pos N))
  have log_le : δ * logb 2 N ≤ logb 2 (min (T : ℝ) (N / T)) := by
    rw [← logb_rpow_eq_mul_logb_of_pos N_pos]
    exact logb_le_logb_of_le one_lt_two (rpow_pos_of_pos N_pos δ) (le_min le_T le_ratio)
  calc c * δ ^ 2 * N * logb 2 N ^ 2 = c * N * (δ * logb 2 N) ^ 2 := by ring
    _ ≤ c * N * logb 2 (min (T : ℝ) (N / T)) ^ 2 := by gcongr
    _ ≤ S * T := tradeOff N N S T le_rfl (le_div_self N_pos.le (lt_min ε_pos one_pos) (min_le_right _ _))
        ((large N hN).trans le_T) ((le_div_comm₀ C_pos T_pos).1 ((large N hN).trans le_ratio))
        𝒜 ((min_le_left _ _).trans successful)

/-- **`O((N / T) log N)` bits are not enough once `log min(T, N / T)` grows faster than `√(log N)`.** -/
theorem beyond_one_logarithm : BeyondOneLogarithm := by
  intro ε a ε_pos
  obtain ⟨c, c_pos, C, C_pos, tradeOff⟩ := function_lower_bound (min ε 1) (lt_min ε_pos one_pos) (min_le_right _ _)
  obtain ⟨b, one_le, log_C, large⟩ : ∃ b : ℝ, 1 ≤ b ∧ logb 2 C ≤ b ∧ a / c ≤ b :=
    ⟨max 1 (max (logb 2 C) (a / c)), le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨b, fun N S T _ two_le T_pos grows 𝒜 successful => ?_⟩
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 T_pos
  have log_N : 1 ≤ logb 2 N := one_le_logb one_lt_two (by exact_mod_cast two_le)
  have range : C ≤ min (T : ℝ) (N / T) := (logb_le_logb one_lt_two C_pos (by positivity)).1 <|
    (log_C.trans (le_mul_of_one_le_right (by linarith) (one_le_sqrt.2 log_N))).trans grows
  calc a * N * logb 2 N ≤ c * b ^ 2 * N * logb 2 N := by
        gcongr
        exact (div_le_iff₀' c_pos).1 (large.trans (le_self_pow₀ one_le two_ne_zero))
    _ = c * N * (b * √(logb 2 N)) ^ 2 := by rw [mul_pow, sq_sqrt (by linarith)]; ring
    _ ≤ c * N * logb 2 (min (T : ℝ) (N / T)) ^ 2 := by gcongr
    _ ≤ S * T := tradeOff N N S T le_rfl (le_div_self N_pos.le (lt_min ε_pos one_pos) (min_le_right _ _))
        (range.trans (min_le_left _ _)) ((le_div_comm₀ C_pos T_pos).1 (range.trans (min_le_right _ _)))
        𝒜 ((min_le_left _ _).trans successful)

/-- **A random function needs `Ω(log N)` times as much advice as any permutation.** -/
theorem separation : Separation := by
  intro ε δ ε_pos δ_pos
  obtain ⟨c, c_pos, N₀, hard⟩ := random_functions_need_log_squared ε δ ε_pos δ_pos
  refine ⟨c / 8, by positivity, max N₀ 2, fun N T _ hN le_T T_le => ?_⟩
  have two_le : (2 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have T_pos : (0 : ℝ) < T := (rpow_pos_of_pos (by linarith) δ).trans_le le_T
  have T_le_N : (T : ℝ) ≤ N :=
    T_le.trans ((rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (rpow_one _))
  have log_pos : 1 ≤ logb 2 N := one_le_logb one_lt_two two_le
  let S₀ := Permutations.adviceLength N T
  have S₀_pos : 0 < S₀ := Nat.mul_pos (Nat.mul_pos two_pos (Nat.clog_pos one_lt_two (by omega)))
    (Nat.div_pos ((Nat.cast_le.1 T_le_N).trans (by omega)) (Nat.cast_pos.1 T_pos))
  have easy : (S₀ * T : ℝ) ≤ 8 * N * logb 2 N :=
    calc (S₀ * T : ℝ) ≤ 4 * N * Nat.clog 2 N := by exact_mod_cast Permutations.adviceLength_mul_le N T
      _ ≤ 4 * N * (2 * logb 2 N) := by gcongr; linarith [clog_two_lt_logb_add_one N]
      _ = 8 * N * logb 2 N := by ring
  refine ⟨S₀, S₀_pos, Permutations.exists_inverter N (Nat.cast_pos.1 T_pos),
    fun S 𝒜 successful => le_of_mul_le_mul_right ?_ T_pos⟩
  calc c / 8 * S₀ * logb 2 N * T = c / 8 * logb 2 N * (S₀ * T) := by ring
    _ ≤ c / 8 * logb 2 N * (8 * N * logb 2 N) := by gcongr c / 8 * logb 2 N * ?_
    _ = c * N * logb 2 N ^ 2 := by ring
    _ ≤ S * T := hard N S T (le_of_max_le_left hN) le_T T_le 𝒜 successful

/-- **The separation at `T = √N`.** With `j = log T ≥ 10¹²`, the two sides are `10⁻¹¹ N j² ≥ 10 N j` and `4 N (2 j + 1)`. -/
theorem separation_at_square_root : SeparationAtSquareRoot := by
  intro N T _ square large
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have one_le : 1 ≤ T := Nat.pos_of_ne_zero fun zero => NeZero.ne N (by rw [← square, zero, zero_pow two_ne_zero])
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 one_le
  have square : (T : ℝ) ^ 2 = N := by exact_mod_cast square
  have ratio : (N : ℝ) / T = T := by rw [← square, sq, mul_div_cancel_right₀ _ T_pos.ne']
  have log_N : logb 2 N = 2 * logb 2 T := by rw [← square, logb_pow, Nat.cast_ofNat]
  have long : (2 : ℝ) ^ (10 ^ 6 / √((1 : ℝ) ^ 3)) ≤ T := by
    rw [← le_logb_iff_rpow_le one_lt_two T_pos, one_pow, sqrt_one, div_one]
    linarith only [large, log_N]
  refine ⟨_, Permutations.exists_inverter N one_le, fun S 𝒜 successful => ?_⟩
  have hard := explicit_constants 1 one_pos le_rfl N N S T le_rfl (div_one _).ge long
    ((le_div_comm₀ (by positivity) T_pos).1 (long.trans_eq ratio.symm)) 𝒜 successful.ge
  rw [ratio, min_self] at hard
  have easy : (Permutations.adviceLength N T * T : ℝ) ≤ 4 * N * Nat.clog 2 N := by
    exact_mod_cast Permutations.adviceLength_mul_le N T
  refine Nat.cast_lt.1 (lt_of_mul_lt_mul_right (easy.trans_lt (lt_of_lt_of_le ?_ hard)) T_pos.le)
  have round := clog_two_lt_logb_add_one N
  generalize logb 2 (T : ℝ) = j at large log_N ⊢
  have j_large : 10 ^ 12 ≤ j := by linarith only [large, log_N]
  calc 4 * (N : ℝ) * Nat.clog 2 N = N * (4 * Nat.clog 2 N) := by ring
    _ < N * (10 ^ 12 * j / 10 ^ 11) := mul_lt_mul_of_pos_left (by linarith only [round, log_N, j_large]) N_pos
    _ ≤ N * (j * j / 10 ^ 11) := by gcongr
    _ = 1 ^ 3 / 10 ^ 11 * N * j ^ 2 := by ring

end FunctionInversion
