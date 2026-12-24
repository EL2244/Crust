import PolyhedronDiameter.Abstractions
import PolyhedronDiameter.Polyhedra
import PolyhedronDiameter.Recursion

/-!
# Polyhedra have diameter n^O(√log d) (Theorem 1.1)

The diameter of a polyhedron is less than F(d, n) (`polyhedron_bound`), and the recursion bounds F (`length_bound`,
`asymptotic_length_bound`).
-/

namespace PolyhedronDiameter
open Real

theorem Δ_le_floor {d n : ℕ} {bound : ℝ} (le : F d n ≤ bound) : Δ d n ≤ ⌊bound⌋₊ :=
  (polyhedron_bound d n).le.trans (Nat.cast_le.2 (Nat.le_floor le))

/-- **Theorem 1.1, first bound.** -/
theorem diameter_bound : DiameterBound :=
  length_bound.imp fun _ bound d n hd hn => Δ_le_floor (bound d n hd hn)

/-- **Theorem 1.1, second bound.** -/
theorem asymptotic_diameter_bound : AsymptoticDiameterBound := fun ε hε =>
  (asymptotic_length_bound ε hε).imp fun _ bound d n hd hn => Δ_le_floor (bound d n hd hn)

/-- For n ≥ d ≥ 2, the factors of two can be absorbed in the constant. -/
theorem absorb_twos {d n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hd : 2 ≤ d) (hn : d ≤ n) :
    (2 * n : ℝ) ^ (C * √(logb 2 (2 * d))) ≤ (n : ℝ) ^ (4 * C * √(logb 2 d)) := by
  have npos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have double {k : ℕ} (hk : 2 ≤ k) : logb 2 (2 * k) ≤ 2 * logb 2 k := by
    linarith [logb_two_mul (one_le_two.trans hk), one_le_logb one_lt_two (show (2 : ℝ) ≤ k by exact_mod_cast hk)]
  have root : √(logb 2 (2 * d)) ≤ 2 * √(logb 2 d) := (sqrt_le_left (by positivity)).2 <| by
    linarith [double hd, logb_two_natCast_nonneg d, sq_sqrt (logb_two_natCast_nonneg d)]
  rw [← two_rpow_mul_logb npos, ← two_rpow_mul_logb (mul_pos two_pos npos)]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left root hC) (double (hd.trans hn))
    (by exact_mod_cast logb_two_natCast_nonneg (2 * n)) (by positivity)).trans_eq (by ring)

/-- **The abstract.** -/
theorem short_paths : ShortPaths := by
  refine ⟨4 * 2010, ?_⟩
  rintro m _ n Q hQ rfl hd count u v
  have hn := hQ.dim_le count.le u.2
  have lt := hQ.ediam_lt count.le
  have joined := SimpleGraph.preconnected_of_ediam_ne_top lt.ne_top u v
  obtain ⟨path, isPath, shortest⟩ := joined.exists_path_of_dist
  have short := (SimpleGraph.edist_le_ediam (u := u) (v := v)).trans lt.le
  rw [← joined.coe_dist_eq_edist, ← shortest, Nat.cast_le] at short
  exact ⟨path, isPath,
    (Nat.cast_le.2 short).trans ((F_le_rpow (one_le_two.trans hd) hn).trans (absorb_twos (by norm_num) hd hn))⟩

end PolyhedronDiameter
