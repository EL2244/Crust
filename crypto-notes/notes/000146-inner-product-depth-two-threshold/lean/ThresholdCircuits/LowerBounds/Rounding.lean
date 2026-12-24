import ThresholdCircuits.LowerBounds.IntegerPolynomial
import ThresholdCircuits.LowerBounds.Vanishing

/-!
# Removing the error

Let `M(z)` be a family of points, given by integer polynomials. If `G` nearly vanishes to high order at `M(z)` for all
small `z`, then it vanishes exactly at `M(z)` for all `z`, to a slightly lower order. The reason is that a Taylor
coefficient of `G`, with its denominator cleared, is an integer polynomial that is smaller than 1 on the unit polydisc.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open MvPolynomial

variable {σ ζ : Type} [Fintype σ] [Fintype ζ] {G : MvPolynomial σ ℂ} {m : ℕ}

/-- A polynomial is small near a zero of high order. -/
theorem norm_eval_le_of_vanishes {a b : σ → ℂ} (zero : G.VanishesToOrder a m) {ρ B : ℝ} (pos : 0 < ρ) (le : ρ ≤ 1)
    (bounded : ∀ u : ℂ, ‖u‖ * ρ ≤ 1 → ‖eval (a + u • (b - a)) G‖ ≤ B) : ‖eval b G‖ ≤ ρ ^ m * B := by
  have norm : ‖(ρ : ℂ)‖ = ρ := by simp [pos.le]
  have := schwarz (B := B) (fun u hu => by
    rw [eval_restrictLine, smul_smul]
    exact bounded _ (by rwa [norm_mul, norm_inv, norm, inv_mul_cancel_right₀ pos.ne']))
    (vanishesToOrder_iff.1 zero ((ρ : ℂ)⁻¹ • (b - a))) (norm.trans_le le)
  rwa [eval_restrictLine, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 pos.ne'), add_sub_cancel, norm] at this

/-- **Approximate vanishing for small `z` gives exact vanishing for all `z`.** The denominator of `G` has `a` bits, its
values have `b` bits, and the approximation is accurate to `h` bits. The order drops by `κ`. -/
theorem vanishes_of_nearly_vanishes {a b h κ : ℕ} {B : ℝ} (integral : IsIntPoly fun w => 2 ^ a * eval w G)
    (bounded : ∀ w : σ → ℂ, (∀ i, ‖w i‖ ≤ B + 2) → ‖eval w G‖ ≤ 2 ^ b)
    {M : (ζ → ℂ) → σ → ℂ} (hM : ∀ i, IsIntPoly (M · i)) (hh : 0 < h) (accurate : a + b + (m + κ) ≤ h * κ)
    (near : ∀ z : ζ → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∀ i, ‖M z i‖ ≤ B) ∧
      ∃ M', G.VanishesToOrder M' (m + κ) ∧ ∀ i, ‖M' i - M z i‖ ≤ (1 / 2) ^ h)
    (z : ζ → ℂ) : G.VanishesToOrder (M z) m := by
  have half : (1 / 2 : ℝ) ^ h ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hh.ne'
  have pos : (0 : ℝ) < (1 / 2) ^ h := by positivity
  have budget : (2 : ℝ) ^ (a + b + (m + κ)) * ((1 / 2) ^ h) ^ κ ≤ 1 := by
    rw [← pow_mul, one_div_pow, mul_one_div, div_le_one (by positivity)]
    exact pow_le_pow_right₀ one_le_two accurate
  generalize (1 / 2 : ℝ) ^ h = ρ at near half pos budget
  -- The Taylor coefficients at `M z` in the direction `y` are integer polynomials in `w = (z, y)`.
  obtain ⟨q, value, coefficients⟩ := integral.line (a := fun w : ζ ⊕ σ → ℂ => M fun i => w (.inl i))
    (b := fun w i => w (.inr i)) (fun i => (hM i).comp fun _ => .var _) fun _ => .var _
  refine vanishesToOrder_iff.2 fun y => Polynomial.X_pow_dvd_iff.2 fun j hj => ?_
  have line : q (Sum.elim z y) = .C (2 ^ a) * restrictLine (M z) y G :=
    Polynomial.funext fun u => by rw [value, Polynomial.eval_mul, Polynomial.eval_C, eval_restrictLine]; rfl
  suffices (q (Sum.elim z y)).coeff j = 0 by
    rw [line, Polynomial.coeff_C_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ two_ne_zero)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
  refine (coefficients j).eq_zero (pow_lt_one₀ pos.le (by linarith) d.succ_ne_zero) (fun w hw => ?_) _
  -- For small `w`, the Schwarz lemma bounds `G` on a small disc, and Cauchy's estimate bounds the coefficient.
  obtain ⟨size, M', zero, close⟩ := near _ fun i => hw (.inl i)
  have small (u : ℂ) (hu : ‖u‖ ≤ ρ) : ‖(q w).eval u‖ ≤ 2 ^ a * ((2 * ρ) ^ (j + d + 1 + κ) * 2 ^ b) := by
    rw [value, norm_mul, norm_pow, Complex.norm_two]
    generalize (M fun i => w (.inl i)) = M₀ at size close
    refine mul_le_mul_of_nonneg_left (norm_eval_le_of_vanishes zero (by positivity) (by linarith)
      fun v hv => bounded _ fun i => ?_) (by positivity)
    have step : ‖u * w (.inr i) - (M' i - M₀ i)‖ ≤ 2 * ρ := by
      have := mul_le_of_le_one_right (norm_nonneg u) (hw (.inr i))
      linarith [norm_sub_le (u * w (.inr i)) (M' i - M₀ i), close i, norm_mul u (w (.inr i))]
    rw [show (M' + v • (M₀ + u • (fun i => w (.inr i)) - M')) i =
      M₀ i + (M' i - M₀ i) + v * (u * w (.inr i) - (M' i - M₀ i)) by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [norm_add_le (M₀ i) (M' i - M₀ i), size i, close i, mul_le_mul_of_nonneg_left step (norm_nonneg v)]
  refine le_of_mul_le_mul_right ((cauchy pos small j).trans ?_) (pow_pos pos j)
  exact le_of_eq_of_le (by rw [Nat.succ_eq_add_one]; ring) (mul_le_of_le_one_left (by positivity) budget)

end ThresholdCircuits.LowerBounds
