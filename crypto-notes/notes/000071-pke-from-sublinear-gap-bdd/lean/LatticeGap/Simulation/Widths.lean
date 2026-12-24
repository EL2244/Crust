import LatticeGap.Simulation.Sample
import LatticeGap.Simulation.Threshold
import LatticeGap.Simulation.Simulators
/-!
# The samples of a normalized instance

This is the one place where the value of the gap matters. With the gap `3 n ^ (3/4)`, the width of the scheme's noise is
at least `√q / 0.99` times the width `η = 2 √n / γ` that smooths the dual lattice. The modulus cancels.
-/
noncomputable section
namespace LatticeGap
open Complexity Filter Matrix Real

/-- **Equation 11.1,** `w / η ≥ √q / 0.99`, squared. -/
theorem le_width_mul_gap : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 4 * n * q ≤ 0.99 ^ 2 * (width n q ^ 2 * gap n ^ 2) := by
  have spare : ∀ᶠ n : ℕ in atTop, 2 * (side n : ℝ) ≤ 9 / 4 * n := by growth
  filter_upwards [spare, eventually_gt_atTop 0] with n spare pos q
  have hk : (0 : ℝ) < side n := Nat.cast_pos.2 (Nat.add_pos_left pos _)
  have := pi_pos
  obtain ⟨r, hr⟩ : ∃ r, r = ((2 * side n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := ⟨_, rfl⟩
  have square : r ^ 2 = n ^ 3 / (2 * side n) := by
    rw [hr, ← pow_mul, mul_pow, ← rpow_natCast, ← rpow_natCast _ (2 * 2), ← rpow_mul (by positivity),
      ← rpow_mul n.cast_nonneg, show (-1 / 4 : ℝ) * (2 * 2 : ℕ) = -1 by norm_num,
      show (3 / 4 : ℝ) * (2 * 2 : ℕ) = (3 : ℕ) by norm_num, rpow_neg_one, rpow_natCast, inv_mul_eq_div]
  have large : 2 / 3 * n ≤ r := by
    refine le_of_sq_le_sq ?_ (hr ▸ sq_nonneg _)
    rw [square, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left spare (sq_nonneg (n : ℝ))]
  have product : width n q ^ 2 * gap n ^ 2 = 2.16 * (π * r * q) := by
    simp only [width, gap, hr, mul_pow]
    rw [sq_sqrt (by norm_num), sq_sqrt (by positivity)]
    ring
  rw [product]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul pi_gt_three.le large (by positivity) this.le) q.cast_nonneg,
    mul_nonneg (n.cast_nonneg (α := ℝ)) q.cast_nonneg]

variable {n : ℕ}

theorem gap_pos_of_pos (pos : 0 < n) : 0 < gap n := mul_pos three_pos (rpow_pos_of_pos (Nat.cast_pos.2 pos) _)

theorem Modulus.width_pos (q : Modulus n) (pos : 0 < n) : 0 < width n q.val := by
  have : (0 : ℝ) < side n := Nat.cast_pos.2 (Nat.add_pos_left pos _)
  have : (0 : ℝ) < q.val := Nat.cast_pos.2 q.prime.pos
  have := pi_pos
  unfold width
  positivity

/-- The lattice of an instance, scaled so that its minimum distance is at least `√n`. -/
def Gram.rescaled (G : Gram n) : Matrix (Fin n) (Fin n) ℝ := (n / gap n ^ 2) • G.real

theorem Gram.posDef_rescaled (G : Gram n) (pos : 0 < n) : G.rescaled.PosDef :=
  G.posDef.smul (div_pos (Nat.cast_pos.2 pos) (pow_pos (gap_pos_of_pos pos) 2))

/-- Equation 9.2: the width 1 smooths the dual of the rescaled lattice. -/
theorem IsNormalized.theta_rescaled_le {G : Gram n} {t : Fin n → Binary ℚ} {y : Fin n → ℤ} (h : IsNormalized G t y)
    (pos : 0 < n) : theta G.rescaled ≤ 1 + 1 / 2 ^ n :=
  theta_le_of_long (G.posDef_rescaled pos) fun z hz => by
    rw [Gram.rescaled, quad_smul_left, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (gap_pos_of_pos pos) 2)]
    exact mul_le_mul_of_nonneg_left (h.sparse z hz) n.cast_nonneg

/-- A sample whose vector is `m ≥ 1` times as wide as the noise of the scheme, and whose error is scaled by `b`. The
error has the variance `ν = τ + ‖x‖² / 2`, in units of `w = |b| m · width`. -/
theorem isSpread_dualSample : ∀ᶠ n : ℕ in atTop, ∀ (q : Modulus n) (Q : Query n) (y : Fin n → ℤ),
    IsNormalized Q.gram Q.target y → 1 / 2 ≤ Q.τ.val → ∀ {m b w : ℝ}, 1 ≤ m → b ≠ 0 → w = |b| * m * width n q.val →
      ∀ (N : ℕ) [NeZero N] (c : Fin n → ℚ) (a : ℝ),
        IsSpread (noisySample q.val N (dualGaussian Q.gram (m * width n q.val / √2) c) (fun i => c i)
            (b • offset Q.target y) a (w * √Q.τ.val)) (profile Q.gram.rescaled m)
          (floorGaussian N a (w * √(Q.τ.val + quad Q.gram.real (offset Q.target y) / 2))) := by
  filter_upwards [mass_dualGaussian_le, le_width_mul_gap, eventually_gt_atTop 0] with n sampler ratio pos
  rintro q Q y normal half m b _ hm hb rfl N _ c a
  have hτ : (1 / 2 : ℝ) ≤ Q.τ.val := by simpa using (Rat.cast_le (K := ℝ)).2 half
  have hq : (0 : ℝ) < q.val := Nat.cast_pos.2 q.prime.pos
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 pos
  have hγ := gap_pos_of_pos pos
  have hw := q.width_pos pos
  specialize ratio q.val
  generalize width n q.val = w at hw ratio
  generalize (Q.τ.val : ℝ) = τ at hτ
  have variance : (m * w / √2) ^ 2 = m ^ 2 * (w ^ 2 / 2) := by rw [div_pow, sq_sqrt two_pos.le]; ring
  have added : (|b| * m * w * √τ) ^ 2 = (|b| * m * w) ^ 2 * τ := by rw [mul_pow, sq_sqrt (by positivity)]
  have inherited : quad ((m ^ 2 * (w ^ 2 / 2)) • Q.gram.real) (b • offset Q.target y) =
      (|b| * m * w) ^ 2 * (quad Q.gram.real (offset Q.target y) / 2) := by
    rw [quad_smul_left, quad_smul_right, ← sq_abs b]
    ring
  have below := sampler Q.gram (m * w / √2) (by positivity) (fun z hz => by
    rw [variance, mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (by positivity) (quad_nonneg Q.gram.posDef _))
      (one_le_pow₀ hm))
    linarith only [show (2 : ℝ) ^ n ≤ q.val by exact_mod_cast q.lower, mul_le_mul_of_nonneg_right hn hq.le, ratio, hq,
      mul_le_mul_of_nonneg_left (normal.sparse z hz) (sq_nonneg w)]) c
  rw [variance] at below
  have hS := Q.gram.posDef.smul (show 0 < m ^ 2 * (w ^ 2 / 2) by positivity)
  have spread := isSpread_noisySample (q := q.val) (N := N) (x := b • offset Q.target y) (w := |b| * m * w * √τ) hS
    (by positivity) (by rw [added, inherited]; gcongr; linarith only [normal.near, hτ]) (by positivity) below a
  rw [added, inherited, ← mul_add, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)] at spread
  refine spread.mono fun v => mul_le_mul_of_nonneg_left (classMass_le_classMass (hS.smul (by positivity))
    ((Q.gram.posDef_rescaled pos).smul (by positivity)) (fun z => ?_) v) (by positivity)
  simp only [Gram.rescaled, smul_smul, quad_smul_left]
  refine mul_le_mul_of_nonneg_right ?_ (quad_nonneg Q.gram.posDef z)
  rw [div_mul_div_comm, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ratio (mul_nonneg (sq_nonneg m) hq.le)]

end LatticeGap
