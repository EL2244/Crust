import LatticeGap.Simulation.UniformRatio
import Shared.LinearAlgebra.GrowthTactic
/-!
# The lattice `√n ℤⁿ`

This lattice meets the hypotheses of `Smoothing` and `RatioIsUniform`. At the width from which the ratio is uniform, a
single Gaussian vector of its dual is as far from uniform modulo `q` as it could be.
-/
noncomputable section
namespace LatticeGap
open Filter Finset Matrix Real

variable {n q : ℕ}

/-- The basis of `√n ℤⁿ`. -/
def cubic (n : ℕ) (i : Fin n) : Space n := EuclideanSpace.single i √n

private theorem gram_cubic : gram ℝ (cubic n) = (n : ℝ) • 1 := Matrix.ext fun i j => by
  by_cases h : i = j <;> simp [cubic, EuclideanSpace.inner_single_left, h]

private theorem cubic_independent : LinearIndependent ℝ (cubic n) := Fintype.linearIndependent_iff.2 fun x h i => by
  simpa [cubic, Pi.single_apply, i.pos.ne'] using congr($h i)

private theorem sq_le_quad_one (u : Fin n → ℤ) (i : Fin n) : (u i : ℝ) ^ 2 ≤ quad 1 (ofInt u) := by
  rw [quad, one_mulVec, sq]
  exact single_le_sum (f := fun i => (u i * u i : ℝ)) (fun _ _ => mul_self_nonneg _) (mem_univ i)

/-- **The hypotheses of the smoothing theorem can be met,** in every rank. -/
theorem cubic_is_smooth (n : ℕ) :
    LinearIndependent ℝ (cubic n) ∧ mass 1 (lattice (cubic n) : Set (Space n)) ≤ 1 + 1 / 2 ^ n := by
  refine ⟨cubic_independent, ?_⟩
  rw [mass_one_lattice cubic_independent]
  refine theta_le_of_long (posDef_gram_of_linearIndependent cubic_independent) fun y nonzero => ?_
  obtain ⟨i, (hi : y i ≠ 0)⟩ := Function.ne_iff.1 nonzero
  have one : (1 : ℝ) ≤ (y i : ℝ) ^ 2 := mod_cast Int.add_one_le_of_lt (by positivity : 0 < y i ^ 2)
  rw [gram_cubic, quad_smul_left]
  exact le_mul_of_one_le_right n.cast_nonneg (one.trans (sq_le_quad_one y i))

/-- The vectors modulo `q` whose entries lie between `-R` and `R`. -/
private def box (n q R : ℕ) : Finset (Fin n → ZMod q) := (Fintype.piFinset fun _ => Icc (-R : ℤ) R).image ofInt

/-- A Gaussian dual vector of width `s` nearly always has all its coordinates below `s n`. -/
private theorem le_pr_box [NeZero q] {s : ℝ} {R : ℕ} {μ : Law (Fin n → ZMod q)} (hn : 0 < n) (hs : 0 < s)
    (hR : s * n ≤ R) (gaussian : IsDualGaussian (cubic n) s μ) : 1 - 1 / 3 ^ n ≤ μ.pr (· ∈ box n q R) := by
  have hB := cubic_independent (n := n)
  have hS := ((posDef_gram_of_linearIndependent hB).smul (pow_pos hs 2)).inv
  have masses := (isDualGaussian_iff hB hs).1 gaussian
  have inverse : (s ^ 2 • gram ℝ (cubic n))⁻¹ = (s ^ 2 * n)⁻¹ • 1 := inv_eq_right_inv <| by
    rw [gram_cubic, smul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (by positivity),
      one_smul]
  generalize (s ^ 2 • gram ℝ (cubic n))⁻¹ = S at hS masses inverse
  have tail := tail_mass_le hS (Fintype.card_fin n).le (X := {u | ofInt u ∈ box n q R}) fun u outside => by
    obtain ⟨i, hi⟩ := not_forall.1 fun h => outside (mem_image_of_mem _ (Fintype.mem_piFinset.2 h))
    have large : (R : ℝ) ≤ |(u i : ℝ)| := mod_cast (not_le.1 fun h => hi (mem_Icc.2 (abs_le.1 h))).le
    rw [inverse, quad_smul_left, le_inv_mul_iff₀ (by positivity)]
    linarith [sq_le_quad_one u i, (pow_le_pow_left₀ (by positivity) (hR.trans large) 2).trans_eq (sq_abs _)]
  have inside : ∑ c ∈ box n q R, classMass S c = sumOn (pointWeight S) {u | ofInt u ∈ box n q R} := by
    simp only [classMass, sumOn_eq_tsum_ite]
    rw [← Summable.tsum_finsetSum fun c _ => by simpa using (summable_weight hS 0).ite (ofInt · = c)]
    exact tsum_congr fun u => by simp [pointWeight]
  have pos := one_pos.trans_le (one_le_theta hS)
  rw [show μ.pr (· ∈ box n q R) = ∑ c ∈ box n q R, μ.mass c by simp [Law.pr_eq, Law.ex_eq_sum_mass]]
  simp only [masses, ← sum_div, inside, le_div_iff₀ pos, sub_mul, one_div_mul_eq_div]
  linarith

/-- **The parts of the ratio are not uniform.** For `√n ℤⁿ` and the width `√q / 0.99`, the statistical distance of one
Gaussian dual vector modulo `q` from a uniform vector is nearly 1. -/
theorem parts_are_not_uniform : ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 2 ^ n ≤ q → ∀ μ : Law (Fin n → ZMod q),
    IsDualGaussian (cubic n) (√q / 0.99) μ → 1 - 2 / 3 ^ n ≤ statDist μ (unif (Fin n → ZMod q)) := by
  have large : ∀ᶠ n : ℕ in atTop, (16 * n) ^ 2 ≤ 2 ^ n := by growth
  filter_upwards [large, eventually_ge_atTop 1] with n large hn q _ hq μ gaussian
  have root : 16 * n ≤ √q := le_sqrt_of_sq_le (mod_cast large.trans hq)
  have one : (1 : ℝ) ≤ n := mod_cast hn
  have pos : 0 < √q := by linarith
  have likely := le_pr_box hn (by positivity) (Nat.le_ceil _) gaussian
  have radius := Nat.ceil_lt_add_one (by positivity : 0 ≤ √q / 0.99 * n)
  generalize ⌈√q / 0.99 * n⌉₊ = R at likely radius
  -- The box covers at most a third of the residues in each coordinate.
  have narrow : (2 * R + 1 : ℝ) ≤ q / 3 := by
    rw [show (0.99 : ℝ) = 99 / 100 by norm_num] at radius
    linarith [mul_le_mul_of_nonneg_left root pos.le, mul_le_mul_of_nonneg_left one pos.le, mul_self_sqrt q.cast_nonneg]
  have count : #(box n q R) ≤ (2 * R + 1) ^ n := card_image_le.trans_eq <| by
    simp [show (R + 1 + R : ℤ).toNat = 2 * R + 1 by omega]
  have unlikely : (unif (Fin n → ZMod q)).pr (· ∈ box n q R) ≤ 1 / 3 ^ n := by
    rw [show (unif (Fin n → ZMod q)).pr (· ∈ box n q R) = #(box n q R) / q ^ n by simp [pr_unif],
      div_le_iff₀ (pow_pos (sqrt_pos.1 pos) n), one_div_mul_eq_div, ← div_pow]
    exact le_trans (mod_cast count) (pow_le_pow_left₀ (by positivity) narrow n)
  rw [← mul_one_div]
  linarith [(close_statDist μ (unif _)).pr_le (· ∈ box n q R)]

end LatticeGap
