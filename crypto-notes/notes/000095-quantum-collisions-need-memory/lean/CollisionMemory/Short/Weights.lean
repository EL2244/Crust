import Mathlib

/-!
# The weights for one query

A weighted norm has two parameters `r` and `κ`. For the true norm they are `1/|θ|²` and `1/θ²`. Taking `r = (1 + γ)/|θ|²` puts
a weight `1 + γ` on each particle. `Step` lists the conditions under which one query leads from the parameters `r'`, `κ'`
to `r`, `κ`.
-/

noncomputable section
namespace CollisionMemory.Short
open ComplexConjugate

/-- For real `θ`, the probability that a position joins a given cluster. -/
def hit (θ : ℂ) : ℂ := 1 - Complex.exp (-θ ^ 2)

/-- The squared size of the indicator of that event. It equals `hit θ` if `θ` is real. -/
def hitNorm (θ : ℂ) : ℝ := 1 - 2 * (Complex.exp (-θ ^ 2)).re + Real.exp (‖θ‖ ^ 2 - 2 * (θ ^ 2).re)

/-- We compare the weighted norm with one in which a position joins clusters at a real rate `p`. Their exponents differ by
a quadratic form, with the coefficients `gap`, `tilt` and `drift`. -/
def gap (θ : ℂ) (r p : ℝ) : ℝ := p - r * hitNorm θ

@[inherit_doc gap] def tilt (θ : ℂ) (r p : ℝ) : ℂ := p - r * conj (hit θ)

@[inherit_doc gap] def drift (θ κ : ℂ) (p : ℝ) : ℂ := p - κ * hit θ

/-- Completing the square in that form changes `r` and `κ` to these values. -/
def newR (θ : ℂ) (r p : ℝ) : ℝ := r + ‖tilt θ r p‖ ^ 2 / gap θ r p

@[inherit_doc newR] def newκ (θ : ℂ) (r : ℝ) (κ : ℂ) (p : ℝ) : ℂ := κ + drift θ κ p * (tilt θ r p / gap θ r p)

/-- The norm with the parameters `r`, `κ` is below one with a real rate `high`, and the norm with `r'`, `κ'` is above the
same one with the rate `low`. The three comparisons together lose a factor `exp cost`. -/
def Step (θ : ℂ) (r : ℝ) (κ : ℂ) (r' : ℝ) (κ' : ℂ) (cost : ℝ) : Prop :=
  ∃ low high : ℝ, 0 < low ∧ low ≤ high ∧ high ≤ r ∧ 0 < gap θ r high ∧ gap θ r' low < 0 ∧
    newR θ r high ≤ newR θ r' low ∧ newκ θ r κ high = newκ θ r' κ' low ∧
    high / low - 1 + 0.1825 * (‖drift θ κ high‖ ^ 2 / gap θ r high + ‖drift θ κ' low‖ ^ 2 / -gap θ r' low) ≤ cost

theorem hitNorm_eq (θ : ℂ) : (hitNorm θ : ℂ) =
    1 - Complex.exp (-conj θ ^ 2) - Complex.exp (-θ ^ 2) + Complex.exp (conj θ * θ - conj θ ^ 2 - θ ^ 2) := by
  have twice (z : ℂ) : 2 * (z.re : ℂ) = conj z + z := by rw [add_comm, Complex.add_conj]; push_cast; rfl
  rw [hitNorm]
  push_cast
  rw [twice, twice, ← Complex.exp_conj, map_neg, map_pow, ← Complex.conj_mul', sub_add_eq_sub_sub, sub_add_eq_sub_sub]

variable {θ : ℂ}

theorem norm_hit_sub (small : ‖θ‖ ^ 2 ≤ 1 / 3) : ‖hit θ - θ ^ 2‖ ≤ (‖θ‖ ^ 2) ^ 2 := by
  have := Complex.norm_exp_sub_one_sub_id_le (x := -θ ^ 2) (by rw [norm_neg, norm_pow]; linarith)
  rwa [norm_neg, norm_pow, show Complex.exp (-θ ^ 2) - 1 - -θ ^ 2 = -(hit θ - θ ^ 2) by rw [hit]; ring, norm_neg] at this

theorem abs_hitNorm_sub (small : ‖θ‖ ^ 2 ≤ 1 / 3) : |hitNorm θ - ‖θ‖ ^ 2| ≤ 11 * (‖θ‖ ^ 2) ^ 2 := by
  have three (x y z : ℂ) : ‖x - conj y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_sub_le (x - conj y) z, norm_sub_le x (conj y), Complex.norm_conj y]
  have size := three (conj θ * θ) (θ ^ 2) (θ ^ 2)
  rw [map_pow, norm_mul, Complex.norm_conj, norm_pow] at size
  replace size : ‖conj θ * θ - conj θ ^ 2 - θ ^ 2‖ ≤ 3 * ‖θ‖ ^ 2 := by linarith
  have taylor := (Complex.norm_exp_sub_one_sub_id_le (size.trans (by linarith))).trans
    (pow_le_pow_left₀ (norm_nonneg _) size 2)
  have eq : ((hitNorm θ - ‖θ‖ ^ 2 : ℝ) : ℂ) =
      Complex.exp (conj θ * θ - conj θ ^ 2 - θ ^ 2) - 1 - (conj θ * θ - conj θ ^ 2 - θ ^ 2) -
        conj (θ ^ 2 - hit θ) - (θ ^ 2 - hit θ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, hitNorm_eq, ← Complex.conj_mul']
    simp only [hit, map_sub, map_one, map_pow, map_neg, ← Complex.exp_conj]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, eq]
  exact (three _ _ _).trans (by linarith [norm_hit_sub small, norm_sub_rev (hit θ) (θ ^ 2)])

/-- The tilt is where the distance of `θ` from the real axis enters. -/
theorem norm_tilt_le (small : ‖θ‖ ^ 2 ≤ 1 / 3) {r : ℝ} (nonneg : 0 ≤ r) (p : ℝ) :
    ‖tilt θ r p‖ ≤ |gap θ r p| + r * (‖θ‖ * (2 * |θ.im|) + 12 * (‖θ‖ ^ 2) ^ 2) := by
  have eq : tilt θ r p = (gap θ r p : ℂ) +
      r * (conj θ * (θ - conj θ) + ((hitNorm θ - ‖θ‖ ^ 2 : ℝ) - conj (hit θ - θ ^ 2))) := by
    rw [tilt, gap, map_sub, map_pow]
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg nonneg]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le_of_le ?_ ((norm_sub_le _ _).trans ?_)) nonneg)
  · simp [Complex.sub_conj, abs_mul]
  · rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    linarith [abs_hitNorm_sub small, norm_hit_sub small]

end CollisionMemory.Short
