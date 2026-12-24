import Mathlib

/-! # Limits and numerical bounds for the arccosine -/

open Filter Topology Real

namespace Bisection

/-- The limit of Sheppard's formula when the covariance and the variance grow linearly. -/
theorem tendsto_arccos_ratio (a b c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun R : ℕ => 3 / 2 * (arccos ((a + b * R) / (c + d * R)) / π)) atTop
      (𝓝 (3 / (2 * π) * arccos (b / d))) :=
  ((tendsto_add_mul_div_add_mul_atTop_nhds a c b hd).arccos.const_mul _).congr fun R => by ring

/-- A numerical bound on the arccosine, from a guess `y` for half of it. It uses `cos 2y = 1 - 2 sin² y` and
`sin y > y - y³/6`. -/
theorem mul_arccos_lt {x c : ℝ} (y : ℝ) (h0 : 0 < y) (h1 : y ≤ 1) (cosine : 1 - 2 * (y - y ^ 3 / 6) ^ 2 ≤ x)
    (small : 3 * y < c * 3.1415) : 3 / (2 * π) * arccos x < c := by
  have sine : (y - y ^ 3 / 6) ^ 2 ≤ sin y ^ 2 :=
    pow_le_pow_left₀ (by linarith [pow_le_of_le_one h0.le h1 (n := 3) (by decide)]) (sin_gt_sub_cube h0).le 2
  have angle : arccos x ≤ 2 * y := by
    rw [← arccos_cos (x := 2 * y) (by linarith) (by linarith [pi_gt_three])]
    exact arccos_le_arccos (by linarith [cos_two_mul_eq_one_sub y])
  rw [div_mul_eq_mul_div, div_lt_iff₀ two_pi_pos]
  linarith [mul_lt_mul_of_pos_left pi_gt_d4 (show 0 < c by linarith)]

end Bisection
