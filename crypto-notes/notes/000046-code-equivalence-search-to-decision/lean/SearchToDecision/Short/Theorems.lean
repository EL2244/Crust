import SearchToDecision.Short.Reduction
import SearchToDecision.Solvers.BlackBox
import SearchToDecision.Statements

/-!
# The cost of the short reduction (Theorem 2.1 and Section 2.3)

Every pair of guessed columns multiplies the cost by about `(qn)²` and divides the error by `q`. So when `q` and `n` are
polynomially related, a constant number of pairs suffices.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

theorem short_reduction_is_black_box : ShortReductionIsBlackBox := by
  refine ⟨138, fun F _ _ _ _ hq n t ε hn _ ht noticeable _ => ?_⟩
  refine (BlackBoxReduction.of_machine (4 * n ^ 2) fun M D width hD gap =>
    Short.exists_solver width.ge hD gap hn ht noticeable).mono ?_ le_rfl
  have five : (5 : ℝ) ≤ card F := Nat.ofNat_le_cast.2 hq
  have three : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (n : ℝ) + card F + len F = d := ⟨_, rfl⟩
  have eight : 8 ≤ d := by linarith
  have length : n ≤ d := by linarith
  have base : ((4 * n ^ 2 : ℕ) : ℝ) + card F + len F ≤ d ^ 3 :=
    calc _ = 4 * (n : ℝ) ^ 2 + (card F + len F) := by push_cast; ring
      _ ≤ 4 * d ^ 2 + d ^ 2 := by gcongr; linarith [le_self_pow₀ (show 1 ≤ d by linarith) two_ne_zero]
      _ ≤ d ^ 3 := by nlinarith only [eight, sq_nonneg d]
  rw [hd, mul_assoc]
  gcongr _ * ?_
  calc _ ≤ d ^ 11 * d ^ 7 * (d ^ 3) ^ 40 := by gcongr
    _ = d ^ 138 := by ring

/-- **Theorem 2.1.** Over a fixed field, a power of `n + q + len F` is at most a power of `n`. -/
theorem short_reduction : ShortReduction := by
  obtain ⟨c, reduction⟩ := short_reduction_is_black_box
  refine fun F _ _ _ _ hq => ⟨(card F + len F + 1) * c, fun n t S ε hn pos ht noticeable small test => ?_⟩
  refine ((reduction F hq n t ε hn pos ht noticeable small).solvable test (by positivity) S.cast_nonneg).mono ?_ le_rfl
  have base : n + card F + len F ≤ n ^ (card F + len F + 1) :=
    calc _ ≤ (card F + len F + 1) * n := by nlinarith only [hn]
      _ ≤ _ := Nat.mul_le_mul_right n (Nat.lt_pow_self (by omega))
  rw [pow_mul (n : ℝ)]
  gcongr
  exact_mod_cast base

/-- **Section 2.3.** One exponent serves in Theorem 2.1 for all `q ≤ 2n`, if field elements have at most `n` bits. -/
theorem short_reduction_one_exponent : ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F →
    ∀ (n t S : ℕ) (ε : ℝ), card F ≤ 2 * n → len F ≤ n → 1 ≤ t → t < (n + 1) / 2 →
      8 / (card F : ℝ) ^ ((n + 1) / 2 / 2) ≤ ε → ε ≤ 1 → Distinguishable F n (n / 2) S ε →
        Solvable F (n + 2 * t + 1) ((n + 2 * t + 1) / 2) ((2 * card F * n) ^ (2 * t) / ε ^ 2 * n ^ c * (S + 1))
          (shortSuccess (card F) n t ε) := by
  obtain ⟨c, reduction⟩ := short_reduction_is_black_box
  refine ⟨3 * c, fun F _ _ _ _ hq n t S ε field bits pos ht noticeable small test => ?_⟩
  have hn : 3 ≤ n := by omega
  refine ((reduction F hq n t ε hn pos ht noticeable small).solvable test (by positivity) S.cast_nonneg).mono ?_ le_rfl
  have base : n + card F + len F ≤ n ^ 3 := by nlinarith only [hn, field, bits, Nat.mul_le_mul hn hn]
  rw [pow_mul (n : ℝ)]
  gcongr
  exact_mod_cast base

/-- If `q^m ≥ n⁵/ε²`, then guessing a few more than `2m` columns makes each error term `O(1/n)`. -/
theorem le_shortSuccess {q ε : ℝ} {n m t : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (pos : 0 < ε) (small : ε ≤ 1)
    (enough : n ^ 5 / ε ^ 2 ≤ q ^ m) (many : m ≤ t) (few : m ≤ (n + 1) / 2 - t) : 1 - 20000 / n ≤ shortSuccess q n t ε := by
  have length : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have double : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have dependent : 2 / q ^ ((n + 1) / 2 - t) ≤ 2 / n := by
    grw [← few, ← enough, small, one_pow, div_one, ← le_self_pow₀ length (by decide)]
  have sampling : 1024 * (n + 1) ^ 4 / (q ^ t * ε ^ 2) ≤ 16384 / n := by
    grw [← many, ← enough, double]
    field_simp
    norm_num
  have unlucky : 2 * (n + 1) ^ 2 * Real.exp (-n) ≤ 48 / n := by
    grw [Real.exp_neg, ← Real.pow_div_factorial_le_exp n n.cast_nonneg 3, double]
    field_simp
    norm_num [Nat.factorial]
  have total : 2 / (n : ℝ) + 16384 / n + 48 / n ≤ 20000 / n := by rw [← add_div, ← add_div]; gcongr; norm_num
  unfold shortSuccess
  linarith

theorem polynomial_for_large_fields : PolynomialForLargeFields := by
  obtain ⟨c, reduction⟩ := short_reduction_is_black_box
  intro d
  obtain ⟨m, hm⟩ : ∃ m, m = d * (5 + d * 2) := ⟨_, rfl⟩
  refine ⟨(d + 2) * (2 * (m + 1) + 2 + c + 1), m + 1, ?_⟩
  filter_upwards [eventually_gt_atTop (4 ^ d), eventually_ge_atTop (4 * m + 4), eventually_ge_atTop 2000000]
    with n notSmall long large F _ _ _ _ lower upper bits test
  have hq : 5 ≤ card F := lt_of_pow_lt_pow_left₀ d (Nat.zero_le _) (notSmall.trans_le lower)
  have field : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  have length : (2000000 : ℝ) ≤ n := Nat.ofNat_le_cast.2 large
  have power : (1 : ℝ) ≤ n ^ d := one_le_pow₀ (by linarith)
  have small : 1 / (n : ℝ) ^ d ≤ 1 := div_le_one_of_le₀ power (by positivity)
  have enough : (n : ℝ) ^ 5 * (n ^ d) ^ 2 ≤ card F ^ m := by
    rw [← pow_mul, ← pow_add, hm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left lower _
  have noticeable : 8 / (card F : ℝ) ^ ((n + 1) / 2 / 2) ≤ 1 / n ^ d := by
    grw [← show m ≤ (n + 1) / 2 / 2 by omega, ← enough]
    field_simp
    grw [← power, ← length]
    norm_num
  refine ((reduction F hq n (m + 1) _ (by omega) (by omega) (by omega) noticeable small).solvable test (by positivity)
    (by positivity)).mono ?_ (le_trans ?_ (le_shortSuccess (m := m) field (by omega) (by positivity) small
      (le_trans (le_of_eq (by field_simp)) enough) (by omega) (by omega)))
  · -- Each factor of the size is at most a power of `z = n^(d+2)`.
    replace upper : (card F : ℝ) ≤ n ^ d := by exact_mod_cast upper
    replace bits : (len F : ℝ) ≤ n ^ d := by exact_mod_cast bits
    obtain ⟨z, hz⟩ : ∃ z, (n : ℝ) ^ (d + 2) = z := ⟨_, rfl⟩
    have three : n ^ d * n * 3 ≤ z := by rw [← hz, pow_succ, pow_succ]; gcongr; linarith
    have first : (n : ℝ) ≤ n ^ d * n := le_mul_of_one_le_left (by linarith) power
    have second : (n : ℝ) ^ d ≤ n ^ d * n := le_mul_of_one_le_right (by linarith) (by linarith)
    have third : (card F * n : ℝ) ≤ n ^ d * n := by gcongr
    have nonneg : 0 ≤ z := by linarith
    rw [pow_mul (n : ℝ), hz, one_div, inv_pow, div_inv_eq_mul, pow_succ z, pow_add z, pow_add z]
    gcongr <;> linarith
  · grw [← length]
    norm_num

end SearchToDecision
