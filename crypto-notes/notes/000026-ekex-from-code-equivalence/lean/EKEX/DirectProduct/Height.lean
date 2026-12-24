import Shared.LinearAlgebra.Convexity
import Shared.LinearAlgebra.Estimates

/-! # The potential, on a logarithmic scale

Let x be the number of Eve's guesses that are right at some positions, divided by what chance would give. Comparing one more
position replaces x by one of two numbers x₀, x₁ whose mean is x. The height rises on average only as far as the guesses lean
towards the true bit. The paper takes the exact rise as the lean; we take its tangent, which is easier to compute. -/

noncomputable section
namespace EKEX
open Real

/-- Very nearly log₂ (1 + x). -/
def height (x : ℝ) : ℝ := log (1 + x) / 0.7

/-- How far the guesses lean towards the bit 1, between -1 and 1. -/
def lean (x₀ x₁ : ℝ) : ℝ := max (-1) (min 1 ((x₁ - x₀) / (0.7 * (2 + x₀ + x₁))))

theorem log_two_bounds : 0.693 ≤ log 2 ∧ log 2 ≤ 0.7 := ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

variable {x y x₀ x₁ : ℝ}

theorem height_nonneg (h : 0 ≤ x) : 0 ≤ height x := div_nonneg (log_nonneg (by linarith)) (by norm_num)

theorem height_mono (h : 0 ≤ x) (le : x ≤ y) : height x ≤ height y :=
  div_le_div_of_nonneg_right (log_le_log (by linarith) (by linarith)) (by norm_num)

theorem height_le (h : 0 ≤ x) : height x ≤ x / 0.7 :=
  div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]) (by norm_num)

theorem le_height_two_pow (n : ℕ) : 0.99 * n ≤ height (2 ^ n) := by
  have := log_le_log (show (0 : ℝ) < 2 ^ n by positivity) (le_add_of_nonneg_left zero_le_one)
  rw [log_pow] at this
  rw [height, le_div_iff₀ (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left log_two_bounds.1 n.cast_nonneg]

theorem lean_comm (x₀ x₁ : ℝ) : lean x₁ x₀ = -lean x₀ x₁ := by
  rw [lean, lean, add_right_comm, ← neg_sub x₁, neg_div]
  generalize (x₁ - x₀) / _ = r
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem abs_lean_le_one (x₀ x₁ : ℝ) : |lean x₀ x₁| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **One more position.** If the true bit is 1, the height rises by at most the lean. -/
theorem height_le_add_lean (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) : height x₁ ≤ height ((x₀ + x₁) / 2) + lean x₀ x₁ := by
  have pos : 0 < (1 + x₁) / (1 + (x₀ + x₁) / 2) := by positivity
  rw [← sub_le_iff_le_add', height, height, ← sub_div, ← log_div (by positivity) (by positivity)]
  refine le_max_of_le_right (le_min ?_ ?_) <;> rw [div_le_iff₀ (by norm_num)]
  · linarith [log_le_log pos (show _ ≤ 2 from (div_le_iff₀ (by positivity)).mpr (by linarith)), log_two_bounds.2]
  · refine (log_le_sub_one_of_pos pos).trans_eq ?_
    field_simp
    ring

/-- A lower bound on the height at 2ⁿ x, for each unit of lean at x. -/
def gain (n : ℕ) : ℝ := max (1 + 0.69 * n) (0.99 * n - 0.52)

theorem gain_pos (n : ℕ) : 0 < gain n := lt_max_of_lt_left (by positivity)

/-- Guesses can lean only where the height, on a finer scale, is large. -/
theorem abs_lean_mul_gain_le (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (n : ℕ) :
    |lean x₀ x₁| * gain n ≤ height (2 ^ n * ((x₀ + x₁) / 2)) := by
  have tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lean a b ≤ (a + b) / (0.7 * (2 + (a + b))) := by
    refine max_le (le_trans (by norm_num) (show (0 : ℝ) ≤ _ by positivity)) ((min_le_right _ _).trans ?_)
    rw [add_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have bound : |lean x₀ x₁| ≤ (x₀ + x₁) / (0.7 * (2 + (x₀ + x₁))) :=
    abs_le'.mpr ⟨tangent h₀ h₁, by rw [← lean_comm, add_comm x₀]; exact tangent h₁ h₀⟩
  rw [le_div_iff₀ (by positivity)] at bound
  have nonneg := abs_nonneg (lean x₀ x₁)
  have one := abs_lean_le_one x₀ x₁
  generalize |lean x₀ x₁| = v at bound nonneg one
  have hx : 0 ≤ (x₀ + x₁) / 2 := by positivity
  replace bound : 0.7 * v * (1 + (x₀ + x₁) / 2) ≤ (x₀ + x₁) / 2 := by linarith
  generalize (x₀ + x₁) / 2 = x at hx bound
  have chord {u z : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hz : 0 < z) : u * log z ≤ log (1 - u + u * z) := by
    simpa using concaveOn_log_Ioi.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hz) (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 u)
  have power : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have scale : v * (n * 0.693) ≤ v * log (2 ^ n) := by
    rw [log_pow]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_two_bounds.1 n.cast_nonneg) nonneg
  have := mul_nonneg nonneg (n.cast_nonneg : (0 : ℝ) ≤ n)
  generalize (2 : ℝ) ^ n = z at power scale
  have more := mul_nonneg nonneg (sub_nonneg.mpr power)
  rw [gain, mul_max_of_nonneg _ _ nonneg, height]
  refine max_le ?_ ?_ <;> rw [le_div_iff₀ (by norm_num)]
  · have first := chord (u := 0.7 * v) (z := z) (by positivity) (by linarith) (by linarith)
    have second : 0.7 * v ≤ log (1 + x) := le_trans (by
      rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]; linarith) (one_sub_inv_le_log_of_pos (by positivity))
    have pos : 0 < 1 - 0.7 * v + 0.7 * v * z := by linarith
    have product := log_le_log (mul_pos pos (show 0 < 1 + x by positivity))
      (show _ ≤ 1 + z * x by linarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr power)])
    rw [log_mul pos.ne' (by positivity)] at product
    linarith
  · have first := chord (z := 0.7 * z) nonneg one (by linarith)
    have less := log_le_log (show 0 < 1 - v + v * (0.7 * z) by linarith) (show _ ≤ 1 + z * x by
      linarith [mul_le_mul_of_nonneg_left (show 0.7 * v ≤ x by linarith [mul_nonneg nonneg hx]) (zero_le_one.trans power)])
    have constant : -0.364 ≤ log 0.7 := by
      have := one_sub_inv_le_log_of_pos (x := 0.7 * 0.7 * 2) (by norm_num)
      rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
        show (0.7 * 0.7 * 2 : ℝ)⁻¹ = 50 / 49 by norm_num] at this
      linarith [log_two_bounds.2]
    rw [log_mul (by norm_num) (by linarith)] at first
    linarith [mul_le_mul_of_nonneg_left constant nonneg]

end EKEX
