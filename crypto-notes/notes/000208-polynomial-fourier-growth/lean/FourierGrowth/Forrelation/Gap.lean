import FourierGrowth.Forrelation.Chain
import FourierGrowth.Forrelation.Hadamard
import Shared.Probability.Concentration.Moments
/-!
# A solution of Forrelation does notice the start of the chain

On the chain that starts at 1, the mean of the forrelation loses a factor of about 0.603 with each link. On the chain
that starts at 0, its mean square is 1/N.
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Finset Function Filter

variable {m k : ℕ}

/-- The hard distribution on `k + 1` strings, for the start `y`. -/
def inputs (k : ℕ) (y : Index m → ℝ) : Law (Position (k + 1) m → Bool) := (chain entry rounding k y).map uncurry

/-- Each link multiplies the mean of the forrelation by the correlation κ, and each rounding by 0.999. -/
theorem ex_chain_forrelationFrom {κ : ℝ}
    (correlation : ∀ a b : Index m, ((unif _).ex fun X => signal X a * echo entry X b) = κ * entry b a)
    (u : Index m → ℝ) {y : Index m → ℝ} (hy : InBox y) :
    ((chain entry rounding k y).ex fun z => forrelationFrom (u * signs (z 0)) (Fin.tail z)) =
      (999 / 1000 * κ) ^ k * (999 / 1000) / 2 ^ m * ∑ a, u a * y a := by
  induction k generalizing u y with
  | zero =>
    simp only [chain, Law.ex_map, forrelationFrom_zero, Fin.cons_zero, Law.ex_div_const, Law.ex_sum, Pi.mul_apply,
      signs, Law.ex_const_mul, ex_rounding_bitSign hy, mul_left_comm (u _) (999 / 1000 : ℝ), ← mul_sum]
    ring
  | succ k ih =>
    have later (X : Source (Index m)) (v : Index m → ℝ) :
        ((chain entry rounding k (echo entry X)).ex fun z => forrelationFrom v z) =
          (999 / 1000 * κ) ^ k * (999 / 1000) / 2 ^ m * ∑ b, hadamard v b * echo entry X b :=
      (Law.ex_congr _ (forrelationFrom_succ v)).trans (ih _ (inBox_echo _ X))
    have term (a b : Index m) :
        ((unif _).ex fun X => entry b a * (u a * (999 / 1000 * (y a * signal X a))) * echo entry X b) =
          999 / 1000 * κ * (u a * y a) * (entry a b * entry b a) := by
      rw [Law.ex_congr _ (ψ := fun X => entry b a * u a * y a * (999 / 1000) * (signal X a * echo entry X b))
        fun X => by ring, Law.ex_const_mul, correlation, entry_comm]
      ring
    simp only [chain, Law.ex_bind, Law.ex_map, Fin.cons_zero, Fin.tail_cons, later, hadamard_eq, sum_mul, Law.ex_sum,
      Law.ex_const_mul, Law.ex_mul_const, Pi.mul_apply, signs, ex_rounding_bitSign (hy.mul (inBox_signal _)), term]
    rw [sum_comm]
    simp only [← mul_sum, sum_entry_mul_entry, ite_true, mul_one]
    ring

/-- The chain that starts at 1 is forrelated on average. -/
theorem pow_le_ex_forrelation (hm : 8 ≤ m) :
    (603 / 1000) ^ k * (999 / 1000) ≤ (inputs k (1 : Index m → ℝ)).ex forrelation := by
  have root : (16 : ℝ) ≤ √(2 ^ m) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hm))
  obtain ⟨κ, large, correlation⟩ := exists_correlation (abs_entry (m := m)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) root)
    (by rw [card_index, div_pow, Real.sq_sqrt (by positivity)]; field_simp) (by simpa using Nat.pow_dvd_pow 2 hm)
  have mean : (inputs k (1 : Index m → ℝ)).ex forrelation = (999 / 1000 * κ) ^ k * (999 / 1000) := by
    simpa [inputs, forrelation_uncurry] using
      ex_chain_forrelationFrom (k := k) correlation 1 (y := 1) fun _ => abs_one.le
  rw [mean]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) k) (by norm_num)

/-- In the chain that starts at 0, the first string is uniform and independent of the others. -/
theorem ex_forrelation_sq : ((inputs (k + 1) (0 : Index m → ℝ)).ex fun x => forrelation x ^ 2) = 1 / 2 ^ m := by
  have first (rest : Fin (k + 1) → Index m → Bool) :
      ((rounding (0 : Index m → ℝ)).ex fun z => forrelationFrom (signs z) rest ^ 2) = 1 / 2 ^ m := by
    obtain ⟨u, length, linear⟩ := exists_coefficients rest
    simp only [linear]
    refine (Law.ex_pi_sum_sq _ univ (fun a (b : Bool) => u a * bitSign b) fun a _ => ?_).trans ?_
    · rw [Law.ex_const_mul, ex_roundBit_bitSign (by simp)]
      simp
    · simpa [mul_pow] using length
  simp only [inputs, chain, Law.ex_bind, Law.ex_map, zero_mul, forrelation_uncurry, Fin.cons_zero, Fin.tail_cons]
  simp only [Law.ex_comm (rounding (0 : Index m → ℝ)), first, Law.ex_const]

/-! ## The thresholds -/

/-- Thresholds for ℓ strings that lie between the two chains. -/
structure Admissible (ℓ : ℕ) (yes no : ℝ) : Prop where
  strings : 2 ≤ ℓ
  pos : 0 < no
  gap : no < yes
  low : yes ≤ (3 / 5) ^ (ℓ - 1)

variable {ℓ : ℕ} {yes no : ℝ}

/-- The thresholds of Forrelation. -/
theorem admissible_two : Admissible 2 (3 / 5) (1 / 100) := ⟨le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- The thresholds of ℓ-fold Forrelation. -/
theorem admissible_multifold (hℓ : 2 ≤ ℓ) : Admissible ℓ (1 / 2 ^ (5 * ℓ)) (1 / 2 ^ (5 * ℓ) / 2) := by
  refine ⟨hℓ, by positivity, half_lt_self (by positivity), ?_⟩
  rw [pow_mul, ← one_div_pow]
  exact (pow_le_pow_left₀ (b := (3 / 5 : ℝ)) (by norm_num) (by norm_num) ℓ).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (ℓ.sub_le 1))

/-- The upper threshold is below the mean on the chain that starts at 1. -/
theorem Admissible.lt_mean (h : Admissible (k + 2) yes no) : yes < (603 / 1000) ^ (k + 1) * (999 / 1000) := by
  have low : yes ≤ (3 / 5) ^ (k + 1) := h.low
  have : (3 / 5 : ℝ) ^ k ≤ (603 / 1000) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  rw [pow_succ] at low ⊢
  linarith [(by positivity : 0 < (3 / 5 : ℝ) ^ k)]

/-! ## The advantage of a solution

Recall that `plusMinus f` is -1 where `f` accepts. -/

/-- By Markov's inequality, a solution accepts with probability at least the excess of the mean over the threshold. -/
theorem ex_solution_le {f : (Position (k + 1) m → Bool) → Bool} (solves : SolvesForrelation yes no f) (nonneg : 0 ≤ yes)
    (μ : Law (Position (k + 1) m → Bool)) : μ.ex (plusMinus f) ≤ 1 - 2 * (μ.ex forrelation - yes) := by
  refine (Law.ex_mono _ (ψ := fun x => 1 - 2 * (forrelation x - yes)) fun x => ?_).trans_eq ?_
  · have : forrelation x ≤ 1 := (abs_le.1 (abs_forrelation_le_one (curry x))).2
    rcases le_total yes (forrelation x) with h | h
    · rw [plusMinus, (solves x).1 h, bitSign_true]
      linarith
    · exact (le_abs_self _).trans (by rw [plusMinus, abs_bitSign]; linarith)
  · simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul]

/-- By Chebyshev's inequality, a solution seldom accepts if the mean square is small. -/
theorem le_ex_solution {f : (Position ℓ m → Bool) → Bool} (solves : SolvesForrelation yes no f) (pos : 0 < no)
    (μ : Law (Position ℓ m → Bool)) : 1 - 2 * ((μ.ex fun x => forrelation x ^ 2) / no ^ 2) ≤ μ.ex (plusMinus f) := by
  refine le_of_eq_of_le ?_ (Law.ex_mono _ (φ := fun x => 1 - 2 * (forrelation x ^ 2 / no ^ 2)) fun x => ?_)
  · rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_div_const]
  · rcases le_total |forrelation x| no with h | h
    · rw [plusMinus, (solves x).2 h, bitSign_false]
      linarith [div_nonneg (sq_nonneg (forrelation x)) (sq_nonneg no)]
    · have := (one_le_div (pow_pos pos 2)).2 ((pow_le_pow_left₀ pos.le h 2).trans_eq (sq_abs _))
      exact le_trans (by rw [plusMinus, abs_bitSign]; linarith) (neg_abs_le _)

/-- The mean square 1/N on the chain that starts at 0 tends to zero. -/
theorem eventually_ex_forrelation_sq_le (k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ((inputs (k + 1) (0 : Index m → ℝ)).ex fun x => forrelation x ^ 2) ≤ ε := by
  simp only [ex_forrelation_sq, ← one_div_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).eventually_le_const pos

/-- **A solution of Forrelation tells the two chains apart**, with an advantage that does not depend on the length. -/
theorem Admissible.exists_advantage (h : Admissible (k + 2) yes no) :
    ∃ δ > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ f : (Position (k + 2) m → Bool) → Bool, SolvesForrelation yes no f →
      δ ≤ |(inputs (k + 1) 1).ex (plusMinus f) - (inputs (k + 1) 0).ex (plusMinus f)| := by
  obtain ⟨δ, pos, excess⟩ : ∃ δ > (0 : ℝ), δ = (603 / 1000) ^ (k + 1) * (999 / 1000) - yes :=
    ⟨_, sub_pos.2 h.lt_mean, rfl⟩
  refine ⟨δ, pos, ?_⟩
  filter_upwards [eventually_ge_atTop 8, eventually_ex_forrelation_sq_le k (mul_pos (half_pos pos) (pow_pos h.pos 2))]
    with m hm square f solves
  have accepts := ex_solution_le solves (h.pos.trans h.gap).le (inputs (k + 1) 1)
  have rejects := le_ex_solution solves h.pos (inputs (k + 1) 0)
  exact le_abs.2 (.inr (by linarith [pow_le_ex_forrelation (k := k + 1) hm, (div_le_iff₀ (pow_pos h.pos 2)).2 square]))

end FourierGrowth.Forrelation
