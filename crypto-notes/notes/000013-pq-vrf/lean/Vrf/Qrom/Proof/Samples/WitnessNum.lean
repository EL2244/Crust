import Mathlib
/-! # Inequalities for the two attackers -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Complex
/-- After `j` steps with a share `f` of marked points: the overlap with the uniform state, and the gap between the amplitudes. -/
def spin (f : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | j + 1 => ((1 - 2 * f) * (spin f j).1 - 2 * f * (1 - f) * (spin f j).2, 2 * (spin f j).1 + (1 - 2 * f) * (spin f j).2)
theorem spin_bounds {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) (j : ℕ) : let c := (spin f j).1; let b := (spin f j).2
    c ^ 2 + f * (1 - f) * b ^ 2 = 1 ∧ |b| ≤ 2 * j ∧ 1 - 2 * f * j ^ 2 ≤ c ∧ 2 * j - 4 / 3 * f * j ^ 3 ≤ b ∧
      c ≤ 1 - 2 * f * j ^ 2 + f ^ 2 * j ^ 4 := by
  induction j with
  | zero => simp [spin]
  | succ j ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    simp only [spin]; push_cast
    generalize (spin f j).1 = x at *; generalize (spin f j).2 = y at *
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    generalize (j : ℝ) = t at *
    have g : 0 ≤ f * (1 - f) := mul_nonneg h0 (by linarith)
    have x1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 (by nlinarith [mul_nonneg g (sq_nonneg y)])
    have fy : |(1 - 2 * f) * y| ≤ 2 * t := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans b
    obtain ⟨x1, x2⟩ := abs_le.1 x1; obtain ⟨b1, b2⟩ := abs_le.1 b; obtain ⟨f1, f2⟩ := abs_le.1 fy
    have u : (1 - f) * y ≤ 2 * t := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 b2), mul_nonneg h0 j0]
    have v : f * y ≤ f * (2 * t) := mul_le_mul_of_nonneg_left b2 h0
    refine ⟨by linear_combination a, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left u h0, mul_le_mul_of_nonneg_left x2 h0]
    · nlinarith
    · have w : 1 - 2 * f * t ^ 2 + (2 * t - 4 / 3 * f * t ^ 3) - f * (2 * t) ≤ x + y - f * y := by linarith
      have := mul_le_mul_of_nonneg_left w h0
      nlinarith [mul_nonneg (sq_nonneg f) (pow_nonneg j0 3), mul_nonneg (sq_nonneg f) (sq_nonneg t), sq_nonneg f]
theorem spin_sq {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) (j : ℕ) : (spin f j).1 ^ 2 ≤ 1 - 4 * j ^ 2 * f + 6 * j ^ 4 * f ^ 2 := by
  obtain ⟨a, -, c, -, e⟩ := spin_bounds h0 h1 j
  have x1 : (spin f j).1 ≤ 1 := (abs_le.1 ((sq_le_one_iff_abs_le_one _).1
    (by nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (spin f j).2)]))).2
  have : (1 - (spin f j).1) ^ 2 ≤ (2 * f * j ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith
theorem spin_zero (j : ℕ) : (spin 0 j).1 = 1 := by
  obtain ⟨-, -, c, -, e⟩ := spin_bounds le_rfl zero_le_one j
  linarith

def turned (m : ℝ) : ℂ := 1 + I * m - m ^ 2
/-- The chance that the control is found unchanged. -/
def stay (K : ℕ) (m : ℝ) : ℝ := ‖(1 + turned m ^ K) / 2‖ ^ 2
theorem norm_turned {m : ℝ} (h : |m| ≤ 1) : ‖turned m‖ ≤ 1 := by
  have m2 : m ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one m).2 h
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply]
  simp [turned, ← ofReal_pow]; nlinarith [sq_nonneg m]
theorem norm_pow_sub {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (K : ℕ) : ‖z ^ K - w ^ K‖ ≤ K * ‖z - w‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show z ^ (K + 1) - w ^ (K + 1) = z * (z ^ K - w ^ K) + w ^ K * (z - w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]; push_cast
    nlinarith [mul_le_of_le_one_left (norm_nonneg (z ^ K - w ^ K)) hz,
      mul_le_of_le_one_left (norm_nonneg (z - w)) (pow_le_one₀ (norm_nonneg w) hw (n := K))]
theorem stay_near (K : ℕ) {m θ : ℝ} (h : |m| ≤ 1) (h' : |θ| ≤ 1) : |stay K m - stay K θ| ≤ 3 * K * |m - θ| := by
  have t : ‖turned m - turned θ‖ ≤ 3 * |m - θ| := by
    rw [show turned m - turned θ = (I - ((m + θ : ℝ) : ℂ)) * ((m - θ : ℝ) : ℂ) by simp only [turned]; push_cast; ring, norm_mul, norm_real,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_I, norm_real, Real.norm_eq_abs]; linarith [abs_add_le m θ]
  have one {m : ℝ} (h : |m| ≤ 1) : ‖(1 + turned m ^ K) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_two, div_le_one two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg _) (norm_turned h) (n := K)]
  have d : |‖(1 + turned m ^ K) / 2‖ - ‖(1 + turned θ ^ K) / 2‖| ≤ 3 * K * |m - θ| / 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← sub_div, add_sub_add_left_eq_sub, norm_div, Complex.norm_two]
    have := (norm_pow_sub (norm_turned h) (norm_turned h') K).trans (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg K))
    linarith
  rw [stay, stay, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [one h, one h', abs_nonneg (‖(1 + turned m ^ K) / 2‖ - ‖(1 + turned θ ^ K) / 2‖)]
theorem stay_zero (K : ℕ) : stay K 0 = 1 := by simp [stay, turned]
theorem stay_pi {K : ℕ} (h : 4 ≤ K) : stay K (Real.pi / K) ≤ Real.pi ^ 2 * (Real.pi / K) ^ 2 := by
  have k : (4 : ℝ) ≤ K := by exact_mod_cast h
  have e : K * (Real.pi / K) = Real.pi := by field_simp
  have t0 : 0 ≤ Real.pi / K := by positivity
  have t1 : Real.pi / K ≤ 1 := by rw [div_le_one (by linarith)]; linarith [Real.pi_le_four]
  generalize Real.pi / K = θ at *
  have n : ‖I * (θ : ℂ)‖ = θ := by simp [t0]
  have x : ‖turned θ - exp (I * θ)‖ ≤ 2 * θ ^ 2 := by
    rw [show turned θ - exp (I * θ) = -(exp (I * θ) - 1 - I * θ) - (θ ^ 2 : ℝ) by simp only [turned]; push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    have := norm_exp_sub_one_sub_id_le (x := I * θ) (n.le.trans t1)
    rw [n] at this
    rw [norm_neg, norm_real, Real.norm_eq_abs, abs_sq]; linarith
  have p : exp (I * θ) ^ K = -1 := by
    rw [← exp_nat_mul, ← exp_pi_mul_I, ← e]; push_cast; ring_nf
  have := (norm_pow_sub (norm_turned (by rwa [abs_of_nonneg t0])) (by rw [mul_comm, norm_exp_ofReal_mul_I]) K).trans
    (mul_le_mul_of_nonneg_left x (Nat.cast_nonneg K))
  rw [p, sub_neg_eq_add, add_comm] at this
  rw [stay, norm_div, Complex.norm_two, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by rw [← e]; linarith) 2
end Vrf.Qrom.Samples.Witness
