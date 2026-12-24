import SumOfPermutations.Definitions
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Numerical

/-! # Choosing `μ` (Corollary 6.3) -/

noncomputable section
namespace SumOfPermutations
open Real
variable {a b N n : ℝ} {q μ : ℕ}

theorem rpow_three_halves {x : ℝ} (h : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' h (by norm_num), rpow_one, sqrt_eq_rpow]

theorem bound_eq (hN : 0 < N) : bound a b N q μ =
    a * √(μ * logb 2 N) * (q / N * √(q / N)) + b * (μ * √μ) * √q / N + N / μ.factorial * (1.01 * q / N) ^ μ := by
  rw [bound, rpow_three_halves (by positivity), rpow_three_halves μ.cast_nonneg]

theorem bound_at_128 : bound 3 40 (2 ^ 128) (2 ^ 121) 15 ≤ 0.095 := by
  rw [bound_eq (by positivity)]
  numerical

/-- If `q / N ≤ 2 ^ (-r)`, then `μ = ⌈2 n / r⌉` makes the last term of the bound at most `1 / N`. -/
theorem exists_multiplicity {r : ℝ} (hN : N = 2 ^ n) (hr : 0 < r) (le : r ≤ n) (hq : q / N ≤ 2 ^ (-r)) :
    ∃ μ : ℕ, 2 ≤ μ ∧ μ < 2 * n / r + 1 ∧ N / μ.factorial * (1.01 * q / N) ^ μ ≤ 1 / N := by
  have pos : 0 < N := hN ▸ rpow_pos_of_pos two_pos n
  have ratio : 2 ≤ 2 * n / r := (le_div_iff₀ hr).2 (by linarith)
  have above := Nat.le_ceil (2 * n / r)
  have two : 2 ≤ ⌈2 * n / r⌉₊ := by exact_mod_cast ratio.trans above
  refine ⟨⌈2 * n / r⌉₊, two, Nat.ceil_lt_add_one (by linarith), ?_⟩
  generalize ⌈2 * n / r⌉₊ = μ at above two
  have factorial : (1.01 : ℝ) ^ μ ≤ μ.factorial := by
    clear above
    induction μ, two using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ μ two ih =>
      have : (2 : ℝ) ≤ μ := by exact_mod_cast two
      rw [pow_succ', Nat.factorial_succ]
      push_cast
      exact mul_le_mul (by linarith) ih (by positivity) (by linarith)
  have power : (q / N) ^ μ ≤ (N * N)⁻¹ := by
    refine (pow_le_pow_left₀ (by positivity) hq μ).trans ?_
    rw [hN, ← rpow_add two_pos, ← rpow_neg zero_le_two, ← rpow_natCast, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [(div_le_iff₀ hr).1 above])
  have : (0 : ℝ) < μ.factorial := by exact_mod_cast μ.factorial_pos
  calc _ = N / μ.factorial * (1.01 ^ μ * (q / N) ^ μ) := by rw [mul_div_assoc, mul_pow]
    _ ≤ N / μ.factorial * (μ.factorial * (N * N)⁻¹) := by gcongr
    _ = _ := by field_simp

/-- The fourth root of `N`. -/
theorem exists_fourth_root (hN : N = 2 ^ n) (hn : 32 ≤ n) : ∃ ρ, ρ = (2 : ℝ) ^ (n / 4) ∧ 8 * n ≤ ρ ∧ √N = ρ * ρ := by
  refine ⟨_, rfl, ?_, by rw [hN, sqrt_eq_rpow, ← rpow_mul zero_le_two, ← rpow_add two_pos]; congr 1; ring⟩
  rw [show n / 4 = (8 : ℕ) + (n / 4 - 8) by push_cast; ring, rpow_add two_pos, rpow_natCast, rpow_def_of_pos two_pos]
  linarith [add_one_le_exp (log 2 * (n / 4 - 8)), mul_le_mul_of_nonneg_right log_two_gt_d9.le (by linarith : 0 ≤ n / 4 - 8)]

/-- The bound of the introduction. -/
theorem exists_bound_le_simple (pos : 0 < N) (hn : 32 ≤ logb 2 N) (q_pos : 1 ≤ q) (q_le : q ≤ N / 128) :
    ∃ μ : ℕ, 2 ≤ μ ∧ μ ≤ logb 2 N ∧ bound 3 40 N q μ ≤ 2 * logb 2 N * (q / N) ^ (3 / 2 : ℝ) + 1000 * √q / N := by
  have one : (1 : ℝ) ≤ q := by exact_mod_cast q_pos
  have σ_pos : 0 < q / N := div_pos (by linarith) pos
  have hN := (two_rpow_logb pos).symm
  obtain ⟨r, hr, seven, le⟩ : ∃ r : ℝ, q / N = 2 ^ (-r) ∧ 7 ≤ r ∧ r ≤ logb 2 N := by
    refine ⟨logb 2 (N / q), by rw [← logb_inv, inv_div, two_rpow_logb σ_pos], ?_,
      logb_le_logb_of_le one_lt_two (div_pos pos (by linarith)) (div_le_self pos.le one)⟩
    exact le_trans (by rw [logb_two_two_pow]; norm_num)
      (logb_le_logb_of_le one_lt_two (by positivity) (show 2 ^ 7 ≤ N / q from (le_div_iff₀ (by linarith)).2 (by linarith)))
  simp only [bound_eq pos, rpow_three_halves σ_pos.le]
  generalize logb 2 N = n at *
  obtain ⟨μ, two, small, third⟩ := exists_multiplicity hN (by linarith) le hr.le
  have μ_le : μ ≤ 0.32 * n := by linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * n) (by norm_num) seven]
  refine ⟨μ, two, by linarith, ?_⟩
  have main : 0 ≤ q / N * √(q / N) := by positivity
  have first : √(μ * n) ≤ 0.6 * n := sqrt_le_iff.2 ⟨by linarith, by nlinarith only [μ_le, hn]⟩
  have last : 1 / N ≤ √q / N := div_le_div_of_nonneg_right (one_le_sqrt.2 one) pos.le
  have second : 40 * (μ * √μ) * (√q / N) ≤ 960 * (√q / N) + 0.2 * n * (q / N * √(q / N)) := by
    have root : 0 ≤ √q / N := by positivity
    obtain few | many := le_total (n / 4) r
    · -- Up to `N ^ (3/4)` queries, `μ ≤ 8`.
      have nine : μ < 9 := by
        exact_mod_cast show (μ : ℝ) < 9 by linarith [(div_le_iff₀ (by linarith)).2 (by linarith : 2 * n ≤ 8 * r)]
      have eight : (μ : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ nine
      have := mul_le_mul eight (sqrt_le_iff.2 ⟨zero_le_three, by linarith⟩ : √μ ≤ 3) (sqrt_nonneg _) (by norm_num)
      linarith [mul_le_mul_of_nonneg_right this root, mul_le_mul_of_nonneg_right hn main]
    · -- Beyond that, the second term is small beside the first.
      obtain ⟨ρ, hρ, large, sq⟩ := exists_fourth_root hN hn
      have ρ_pos : 0 < ρ := by linarith
      have dense : ρ⁻¹ ≤ q / N := by
        rw [hr, hρ, ← rpow_neg zero_le_two]
        exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have rootμ : √μ ≤ ρ / 64 := (sqrt_le_iff.2 ⟨by linarith, by nlinarith only [μ_le, hn]⟩ : √μ ≤ n / 8).trans (by linarith)
      have : 0 ≤ n := by linarith
      refine le_add_of_nonneg_of_le (by positivity) ?_
      calc _ = 40 * (μ * √μ) * (√(q / N) / (ρ * ρ)) := by rw [← sq, sqrt_div q.cast_nonneg, div_div, mul_self_sqrt pos.le]
        _ ≤ 40 * (0.32 * n * (ρ / 64)) * (√(q / N) / (ρ * ρ)) := by gcongr
        _ = 0.2 * n * (ρ⁻¹ * √(q / N)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
  simp only [mul_div_assoc _ √q]
  linarith [mul_le_mul_of_nonneg_right first main, one_div_pos.2 pos]

/-- `1 + x log 2 ≤ 2 ^ x`, with a rounded logarithm. -/
private theorem one_add_le_two_rpow {x : ℝ} (h : 0 ≤ x) : 1 + 0.69 * x ≤ 2 ^ x := by
  rw [rpow_def_of_pos two_pos]
  linarith [add_one_le_exp (log 2 * x), mul_le_mul_of_nonneg_right log_two_gt_d9.le h]

/-- If `q ≤ N / n ^ (2/3)`, then `μ ≥ 0.9 n / log n` makes the last term of the bound small. Here `n = 2 ^ ℓ`. -/
private theorem last_term_le {ℓ : ℝ} (hN : N = 2 ^ n) (hℓ : n = 2 ^ ℓ) (large : 10.5 ≤ ℓ)
    (σ_le : q / N ≤ 2 ^ (-(ℓ * (2 / 3)))) (μ_ge : 0.9 * (n / ℓ) ≤ μ) :
    N / μ.factorial * (1.01 * q / N) ^ μ ≤ 2 ^ (-(n / 20)) := by
  have pos : 0 < N := hN ▸ rpow_pos_of_pos two_pos n
  have ℓ_pos : 0 < ℓ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ (ℓ / 6) := ⟨_, rfl⟩
  have u_pos : 0 < u := hu ▸ rpow_pos_of_pos two_pos _
  have power (k : ℕ) : u ^ k = 2 ^ (ℓ / 6 * k) := by rw [hu, ← rpow_natCast, ← rpow_mul zero_le_two]
  have cube : 3.06 * ℓ ≤ u ^ 3 := by
    rw [power, show ℓ / 6 * (3 : ℕ) = (5 : ℕ) + (ℓ / 2 - 5) by push_cast; ring, rpow_add two_pos, rpow_natCast]
    linarith [one_add_le_two_rpow (x := ℓ / 2 - 5) (by linarith)]
  have many : 2.75 * u ^ 3 ≤ μ := by
    have six : n = u ^ 3 * u ^ 3 := by rw [← pow_add, power, hℓ]; congr 1; push_cast; ring
    have : 3.06 * u ^ 3 ≤ n / ℓ := (le_div_iff₀ ℓ_pos).2 (by
      rw [six]; linarith [mul_le_mul_of_nonneg_left cube (pow_pos u_pos 3).le])
    linarith [pow_pos u_pos 3]
  have μ_pos : (0 : ℝ) < μ := lt_of_lt_of_le (by positivity) many
  have sparse : q / N ≤ (u ^ 4)⁻¹ := by
    rwa [power, ← rpow_neg zero_le_two, show ℓ / 6 * (4 : ℕ) = ℓ * (2 / 3) by push_cast; ring]
  have base : exp 1 * (1.01 * q / N) ≤ μ * (u ^ 7)⁻¹ :=
    calc _ ≤ 2.72 * (1.01 * (u ^ 4)⁻¹) := by
          rw [mul_div_assoc]
          gcongr
          linarith [exp_one_lt_d9]
      _ ≤ 2.75 * u ^ 3 * (u ^ 7)⁻¹ := by
          rw [show 2.75 * u ^ 3 * (u ^ 7)⁻¹ = 2.75 * (u ^ 4)⁻¹ by field_simp]
          linarith [inv_pos.2 (pow_pos u_pos 4)]
      _ ≤ _ := by gcongr
  have stirling : (μ : ℝ) ^ μ / μ.factorial ≤ exp 1 ^ μ := (pow_div_factorial_le_exp (x := μ) μ_pos.le μ).trans_eq (exp_one_pow μ).symm
  have small : (u ^ 7)⁻¹ ^ μ ≤ 2 ^ (-(1.05 * n)) := by
    rw [power, ← rpow_neg zero_le_two, ← rpow_natCast, ← rpow_mul zero_le_two]
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_right μ_ge ℓ_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ ℓ_pos.ne'] at this
    push_cast
    linarith
  have whole : exp 1 ^ μ * (N / μ.factorial * (1.01 * q / N) ^ μ) ≤ exp 1 ^ μ * (N * 2 ^ (-(1.05 * n))) :=
    calc _ = N / μ.factorial * (exp 1 * (1.01 * q / N)) ^ μ := by rw [mul_pow]; ring
      _ ≤ N / μ.factorial * (μ * (u ^ 7)⁻¹) ^ μ := by gcongr
      _ = μ ^ μ / μ.factorial * (N * (u ^ 7)⁻¹ ^ μ) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  refine (le_of_mul_le_mul_left whole (by positivity)).trans_eq ?_
  rw [hN, ← rpow_add two_pos]
  congr 1
  ring

/-- Up to `N / n ^ (2/3)` queries, the bound is `O(1 / √(log n))`. -/
theorem exists_bound_le_vanishing (hN : N = 2 ^ n) (hn : 1449 ≤ n) (hq : q ≤ N / n ^ (2 / 3 : ℝ)) :
    q ≤ N / 128 ∧ ∃ μ : ℕ, 2 ≤ μ ∧ μ ≤ n ∧ bound 3 40 N q μ ≤ 3 / √(logb 2 n) := by
  have pos : 0 < N := hN ▸ rpow_pos_of_pos two_pos n
  have n_pos : 0 < n := by linarith
  have large : 10.5 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two n_pos).2 (le_trans (by numerical) hn)
  have hℓ := (two_rpow_logb n_pos).symm
  generalize logb 2 n = ℓ at *
  have ℓ_pos : 0 < ℓ := by linarith
  have below : 100 * ℓ ≤ n := by
    rw [hℓ, show ℓ = (10 : ℕ) + (ℓ - 10) by push_cast; ring, rpow_add two_pos, rpow_natCast]
    push_cast
    linarith [one_add_le_two_rpow (x := ℓ - 10) (by linarith)]
  have ratio : 100 ≤ n / ℓ := (le_div_iff₀ ℓ_pos).2 below
  have σ_le : q / N ≤ 2 ^ (-(ℓ * (2 / 3))) := by
    rwa [rpow_neg zero_le_two, rpow_mul zero_le_two, ← hℓ, div_le_iff₀' pos, ← div_eq_mul_inv]
  have sparse : q / N ≤ 1 / 128 := σ_le.trans <|
    (rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ -((7 : ℕ) : ℝ) by push_cast; linarith)).trans
      (by rw [rpow_neg zero_le_two, rpow_natCast]; norm_num)
  obtain ⟨μ, μ_ge, μ_le⟩ : ∃ μ : ℕ, 0.9 * (n / ℓ) ≤ μ ∧ μ ≤ 0.91 * (n / ℓ) :=
    ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (a := 0.9 * (n / ℓ)) (by linarith)]⟩
  have μ_le_n : μ ≤ n / 8 := by linarith [div_le_div_of_nonneg_left n_pos.le (by norm_num) (by linarith : 10 ≤ ℓ)]
  refine ⟨by linarith [(div_le_iff₀ pos).1 sparse], μ, by exact_mod_cast show (2 : ℝ) ≤ μ by linarith, by linarith, ?_⟩
  obtain ⟨ρ, -, ρ_ge, sq⟩ := exists_fourth_root hN (by linarith)
  have first : √(μ * n) * (q / N * √(q / N)) ≤ 0.954 * (√ℓ)⁻¹ :=
    calc _ ≤ 0.954 * n / √ℓ * n⁻¹ := by
          refine mul_le_mul (sqrt_le_iff.2 ⟨by positivity, ?_⟩) ?_ (by positivity) (by positivity)
          · rw [div_pow, sq_sqrt ℓ_pos.le, show (0.954 * n) ^ 2 / ℓ = 0.954 ^ 2 * (n / ℓ) * n by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) n_pos.le
          · rw [← rpow_three_halves (by positivity)]
            refine (rpow_le_rpow (by positivity) σ_le (by norm_num)).trans_eq ?_
            rw [← rpow_mul zero_le_two, show -(ℓ * (2 / 3)) * (3 / 2) = -ℓ by ring, rpow_neg zero_le_two, ← hℓ]
      _ = _ := by field_simp
  have second : μ * √μ * (√q / N) ≤ ℓ⁻¹ / 512 :=
    calc _ = μ * √μ * (√(q / N) / (ρ * ρ)) := by rw [← sq, sqrt_div q.cast_nonneg, div_div, mul_self_sqrt pos.le]
      _ ≤ n / ℓ * (n / 8) * (1 / (8 * n * (8 * n))) := by
          have : 0 < ρ := by linarith
          gcongr
          · linarith
          · exact sqrt_le_iff.2 ⟨by linarith, by nlinarith only [μ_le_n, hn]⟩
          · exact sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
      _ = _ := by field_simp; norm_num
  have third : N / μ.factorial * (1.01 * q / N) ^ μ ≤ 0.3 * ℓ⁻¹ := by
    refine (last_term_le hN hℓ large σ_le μ_ge).trans ?_
    rw [rpow_neg zero_le_two, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num)]
    linarith [one_add_le_two_rpow (x := n / 20) (by linarith)]
  have root : 3.2 * ℓ⁻¹ ≤ (√ℓ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ ℓ_pos, ← div_eq_inv_mul, div_sqrt]
    exact le_sqrt_of_sq_le (by linarith)
  rw [bound_eq pos, show logb 2 N = n by rw [hN, logb_two_two_rpow], mul_div_assoc _ √q, div_eq_mul_inv 3]
  linarith [inv_pos.2 ℓ_pos]

end SumOfPermutations
