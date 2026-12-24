import RingLPN.Exact.RealInstance
import RingLPN.Exact.RandomInstance
import Shared.LinearAlgebra.GrowthTactic

/-! # From exact to expected weight (Proposition 8.4)

The mean square of the gap is at least a constant times `n ^ (-2 c - ℓ)` on a real instance, and negligible on a
random one. -/

noncomputable section
namespace RingLPN.Exact
open Complexity Filter Real

theorem sq_le_of_le_mul_sqrt {x c : ℝ} {n : ℕ} (h0 : 0 ≤ x) (le : x ≤ c * √n) : x ^ 2 ≤ c ^ 2 * n :=
  (pow_le_pow_left₀ h0 le 2).trans_eq (by rw [mul_pow, sq_sqrt n.cast_nonneg])

/-- On samples with errors of expected weight `w / 2`, the mean square of the gap is noticeable. -/
theorem real_instance (c ℓ : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∀ (w : ℕ) (D : Distinguisher n ℓ),
    lg n ^ 4 ≤ w → w ≤ c * √n → 1 / (n : ℝ) ^ c ≤ advantageModΦ D (exactWeight n w) →
      4 / (n : ℝ) ^ (2 * c + ℓ + 1) ≤
        (unif (Fin ℓ → R n)).ex fun a => ((expectedWeight n (w / 2)).iid (Fin ℓ)).ex (meanSquare D w a) := by
  obtain ⟨E, pos, hE⟩ : ∃ E : ℝ, 0 < E ∧ exp (3 * c ^ 2) ^ ℓ < E := ⟨_, by positivity, lt_add_one _⟩
  have large : ∀ᶠ n : ℕ in atTop, 16 * (c * √n) ≤ n ∧ 1 ≤ √n ∧ E * n ^ c ≤ 2 ^ (⌈lg n ^ 4⌉₊ / 8) := by growth
  have constant : ∀ᶠ n : ℕ in atTop, 4 * E ^ 2 * (10 * (c + 1) ^ 2) ^ ℓ ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [large.primes, constant.primes] with n ⟨sparse, one, precise⟩ constant w D low high advantage
  have hn := cast_pos (n := n)
  have hw : (0 : ℝ) ≤ w := w.cast_nonneg
  rw [advantageModΦ_eq] at advantage
  -- by Lemma 8.2, the gap is noticeable at some fixed numbers of monomials
  obtain ⟨t, close, noticeable⟩ := exists_counts (n := n) (w := w) (ε := 1 / (E * n ^ c)) (d := w / 8)
    (G := fun e => (unif (Fin ℓ → R n)).ex fun a => gap D a e) (by exact_mod_cast (by linarith : (2 * w : ℝ) ≤ n))
    (fun _ => Law.abs_ex_le_const _ fun _ => abs_gap_le ..)
    (calc _ ≤ exp (3 * c ^ 2) ^ ℓ * (1 / (E * n ^ c)) := by
            gcongr
            exact (div_le_iff₀ hn).2 (by linarith [sq_le_of_le_mul_sqrt hw high])
      _ < E * (1 / (E * n ^ c)) := by gcongr
      _ = 1 / (n : ℝ) ^ c := by field_simp
      _ ≤ _ := advantage)
    (by
      rw [mul_one_div, one_le_div (by positivity)]
      exact precise.trans (pow_le_pow_right₀ one_le_two (Nat.div_le_div_right (Nat.ceil_le.2 low))))
  have half : (w / 2 : ℝ) < n / 2 := by linarith
  have few : level n (w / 2) ≤ 9 / 16 * w := by
    have square : 4 * (w / 2 : ℝ) ^ 2 / n ≤ w / 16 :=
      (div_le_iff₀ hn).2 (by linarith [mul_le_mul_of_nonneg_left (by linarith : (16 * w : ℝ) ≤ n) hw])
    linarith [level_le (n := n) (w := w / 2) (by linarith) (by linarith)]
  rw [expectedWeight_eq_poisson half]
  refine le_trans ?_ (le_meanSquare_real D (le_trans (by linarith) (le_level half)) few close)
  calc 4 / (n : ℝ) ^ (2 * c + ℓ + 1) = 4 / ((n : ℝ) ^ (2 * c + ℓ) * n) := by rw [pow_succ]
    _ ≤ 4 / ((n : ℝ) ^ (2 * c + ℓ) * (4 * E ^ 2 * (10 * (c + 1) ^ 2) ^ ℓ)) := by gcongr
    _ = (1 / (E * n ^ c)) ^ 2 / (10 * ((c + 1) ^ 2 * n) : ℝ) ^ ℓ := by
        rw [← mul_assoc (10 : ℝ), mul_pow _ (n : ℝ), pow_add, pow_mul']
        field_simp
    _ ≤ _ := by
        rw [← sq_abs (Law.ex ..)]
        have square : (w + 1 : ℝ) ^ 2 ≤ (c + 1) ^ 2 * n := sq_le_of_le_mul_sqrt (by linarith) (by linarith)
        gcongr

/-- On uniform pairs it is negligible, by Lemma 8.3. -/
theorem random_instance (c ℓ : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∀ (w : ℕ) (D : Distinguisher n ℓ), lg n ^ 4 ≤ w →
    ((unif (Fin ℓ → R n)).ex fun a => (unif (Fin ℓ → R n)).ex (meanSquare D w a)) ≤ 2 / (n : ℝ) ^ c := by
  have large : ∀ᶠ n : ℕ in atTop, 0 < lg n ∧ 4 ≤ lg n ^ 4 ∧ exp (-(lg n ^ 2 / 2)) ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [large.primes, pr_unbalanced_dual_le ℓ c] with n ⟨pos, four, small⟩ dual w D low
  have many : lg n ^ 2 / 2 ≤ 4 * (1 / lg n ^ 2) * (w / 4 : ℕ) := by
    have : 4 ≤ w := by exact_mod_cast four.trans low
    have : (w : ℝ) ≤ 8 * (w / 4 : ℕ) := by exact_mod_cast (by omega : w ≤ 8 * (w / 4))
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ 1 / (n : ℝ) ^ c + 1 / (n : ℝ) ^ c := (meanSquare_random_le D w (ζ := 1 / lg n ^ 2) (by positivity)).trans
        (add_le_add ((exp_le_exp.2 (neg_le_neg many)).trans small) dual)
    _ = _ := by ring

/-- **Proposition 8.4**, with one more factor `n` lost than in the paper. A distinguisher modulo `Φ` for errors of exact
weight `w` yields a distinguisher for errors of expected weight `w / 2`. -/
theorem advantage_squared (c ℓ : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∀ (w : ℕ) (D : Distinguisher n ℓ),
    lg n ^ 4 ≤ w → w ≤ c * √n → 1 / (n : ℝ) ^ c ≤ advantageModΦ D (exactWeight n w) →
      1 / (n : ℝ) ^ (2 * c + ℓ + 1) ≤ decisionAdvantage (squared D w) (expectedWeight n (w / 2)) := by
  filter_upwards [real_instance c ℓ, random_instance (2 * c + ℓ + 1) ℓ] with n real random w D low high advantage
  refine le_trans (le_of_eq (by ring)) ((div_le_div_of_nonneg_right
    (sub_le_sub (real w D low high advantage) (random w D low)) two_pos.le).trans (le_advantage_squared D w _))

end RingLPN.Exact
