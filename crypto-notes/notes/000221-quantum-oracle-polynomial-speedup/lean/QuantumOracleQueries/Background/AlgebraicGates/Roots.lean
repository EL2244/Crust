import QuantumOracleQueries.Background.AlgebraicGates.Numbers

/-!
# Algebraic numbers can be approximated in polynomial time

The algorithm knows a polynomial that has the number as a root, and a small square around that root. It evaluates the
polynomial on a grid of `(D + 1)²` points in the square, and returns the point where the value is smallest.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Polynomial
open scoped Real

/-- Near a root, the size of a polynomial tells the distance from the root up to a factor of two. -/
theorem exists_radius_of_isRoot {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (root : p.IsRoot z) :
    ∃ r > 0, ∀ v w, ‖v - z‖ < r → ‖w - z‖ < r → ‖p.eval v‖ ≤ ‖p.eval w‖ → ‖v - z‖ ≤ 2 * ‖w - z‖ := by
  -- Write `p` as `(X - z) ^ m * q`, and stay where `q` is within a third of its value at `z`.
  obtain ⟨q, factor, coprime⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
  have hm := ((rootMultiplicity_pos hp).2 root).ne'
  generalize p.rootMultiplicity z = m at factor hm
  have hq : 0 < ‖q.eval z‖ := norm_pos_iff.2 fun h => coprime (dvd_iff_isRoot.2 h)
  obtain ⟨r, hr, steady⟩ := Metric.continuous_iff.1 q.continuous z (‖q.eval z‖ / 3) (by positivity)
  simp only [dist_eq_norm] at steady
  refine ⟨r, hr, fun v w hv hw le => le_of_pow_le_pow_left₀ hm (by positivity) ?_⟩
  have lower := (abs_lt.1 ((abs_norm_sub_norm_le _ _).trans_lt (steady v hv))).1
  have upper := (abs_lt.1 ((abs_norm_sub_norm_le _ _).trans_lt (steady w hw))).2
  have ratio : ‖q.eval w‖ ≤ 2 ^ m * ‖q.eval v‖ := by
    linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two hm) (norm_nonneg (q.eval v))]
  simp only [factor, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow] at le
  refine le_of_mul_le_mul_right (le.trans ?_) (by linarith : 0 < ‖q.eval v‖)
  exact (mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-! ## The grid -/

/-- Number `i` of `D + 1` equally spaced points in an interval of length `1 / M` that contains `x`. -/
def gridPoint (x : ℝ) (M D : ℕ) (i : Fin (D + 1)) : ℚ := ((⌊M * x⌋ : ℤ) + (i.val : ℚ) / (D + 1)) / M

section
variable (x : ℝ) {M : ℕ} (hM : 0 < M) (D : ℕ)
include hM

theorem abs_gridPoint_sub (i : Fin (D + 1)) :
    |gridPoint x M D i - x| = |(i.val : ℝ) / (D + 1) - Int.fract (M * x)| / M := by
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [eq_div_iff pos.ne', ← abs_of_pos pos, ← abs_mul, abs_of_pos pos, gridPoint, ← Int.self_sub_floor]
  congr 1
  push_cast
  field_simp
  ring

/-- All points of the grid are near `x`. -/
theorem gridPoint_near (i : Fin (D + 1)) : |gridPoint x M D i - x| ≤ 1 / M := by
  have nonneg : 0 ≤ (i.val : ℝ) / (D + 1) := by positivity
  have le_one : (i.val : ℝ) / (D + 1) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast i.2.le)
  rw [abs_gridPoint_sub x hM]
  gcongr
  exact abs_le.2 ⟨by linarith [Int.fract_lt_one (M * x)], by linarith [Int.fract_nonneg (M * x)]⟩

/-- One of them is very near. -/
theorem exists_gridPoint_near : ∃ i, |gridPoint x M D i - x| ≤ 1 / (D + 1) := by
  have pos : (0 : ℝ) < D + 1 := by positivity
  have nonneg := mul_nonneg (Int.fract_nonneg (M * x)) pos.le
  have below := (div_le_iff₀ pos).2 (Nat.floor_le nonneg)
  have above := (lt_div_iff₀ pos).2 (Nat.lt_floor_add_one (Int.fract (M * x) * (D + 1)))
  refine ⟨⟨⌊Int.fract (M * x) * (D + 1)⌋₊, (Nat.floor_lt nonneg).2 ?_⟩, ?_⟩
  · exact_mod_cast mul_lt_of_lt_one_left pos (Int.fract_lt_one (M * x))
  · rw [abs_gridPoint_sub x hM]
    refine (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 hM)).trans ?_
    rw [abs_of_nonpos (sub_nonpos.2 below)]
    rw [add_div] at above
    linarith

end

theorem btime_gridPoint (x : ℝ) (M : ℕ) {α : Type} {e : α → Tree} {D : α → ℕ} {i : ∀ a, Fin (D a + 1)} (hD : PTime e D)
    (hi : PTime e i) : BTime e fun a => gridPoint x M (D a) (i a) :=
  ((BTime.const _).addRat (hi.finVal.btime.natCastRat.divRat (hD.btime.natCastRat.addRat (.const 1)))).divRat (.const _)

/-! ## The search -/

/-- **An algebraic number can be approximated in polynomial time.** -/
theorem polyTimeNumber_of_isAlgebraic {z : ℂ} (h : IsAlgebraic ℚ z) : PolyTimeNumber z := by
  obtain ⟨p, hp, root⟩ := h
  obtain ⟨r, hr, compare⟩ := exists_radius_of_isRoot (Polynomial.map_ne_zero hp) ((eval_map_algebraMap p z).trans root)
  simp only [eval_map_algebraMap] at compare
  obtain ⟨M, large⟩ := exists_nat_gt (2 / r)
  have pos : (0 : ℝ) < M := (div_pos two_pos hr).trans large
  have hM : 0 < M := Nat.cast_pos.1 pos
  let point (D : ℕ) (i : Fin (D + 1) × Fin (D + 1)) : ℂ := ⟨gridPoint z.re M D i.1, gridPoint z.im M D i.2⟩
  have distance (D i) : ‖point D i - z‖ ≤ |gridPoint z.re M D i.1 - z.re| + |gridPoint z.im M D i.2 - z.im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have inside (D i) : ‖point D i - z‖ < r := by
    have : 2 * (1 / (M : ℝ)) < r := by rw [mul_one_div]; exact (div_lt_iff₀' pos).2 ((div_lt_iff₀ hr).1 large)
    linarith [distance D i, gridPoint_near z.re hM D i.1, gridPoint_near z.im hM D i.2]
  have computed {α : Type} {e : α → Tree} {D : α → ℕ} {i : ∀ a, Fin (D a + 1) × Fin (D a + 1)} (hD : PTime e D)
      (hi : PTime e i) : ComputedExactly e fun a => point (D a) (i a) :=
    ⟨_, _, btime_gridPoint z.re M hD hi.fst, btime_gridPoint z.im M hD hi.snd, fun _ => rfl⟩
  obtain ⟨best, search, smallest⟩ := Listed.exists_argmax (e := (enc : ℕ → Tree))
    (f := fun D i => -‖p.aeval (point D i)‖) (by ptime)
    ((((computed PTime.self.weaken PTime.var.snd).aeval p).pdec_norm_le
      ((computed PTime.self.weaken PTime.var.fst).aeval p)).congr fun _ => neg_le_neg_iff)
  refine ⟨_, computed PTime.self search, approaches_iff.2 ⟨4, fun D => ?_⟩⟩
  obtain ⟨i, hi⟩ := exists_gridPoint_near z.re hM D
  obtain ⟨j, hj⟩ := exists_gridPoint_near z.im hM D
  rw [div_eq_mul_one_div]
  linarith [compare _ _ (inside D (best D)) (inside D (i, j)) (neg_le_neg_iff.1 (smallest D (i, j))), distance D (i, j)]

end QuantumOracleQueries
