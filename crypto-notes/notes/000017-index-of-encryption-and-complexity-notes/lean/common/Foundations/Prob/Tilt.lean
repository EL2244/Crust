import Foundations.Prob.Indist

/-! Laws given by a density, and the moments of such densities. -/

noncomputable section

namespace Pke

open Real

variable {Ω : Type}

/-- The law whose density with respect to μ is f. -/
def Law.tilt (μ : Law Ω) (f : Ω → ℝ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : μ.ex f = 1) : Law Ω where
  ex := μ.ex ∘ₗ LinearMap.pi fun ω => f ω • LinearMap.proj ω
  ex_nonneg _ h := μ.ex_nonneg _ fun ω => by simpa using mul_nonneg (h0 ω) (h ω)
  ex_one := (congrArg μ.ex (funext fun ω => by simp)).trans h1

@[simp] theorem Law.ex_tilt (μ : Law Ω) {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (h1 : μ.ex f = 1) (φ : Ω → ℝ) :
    (μ.tilt f h0 h1).ex φ = μ.ex fun ω => f ω * φ ω :=
  congrArg μ.ex (funext fun ω => by simp)

theorem sub_sqrt_le {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) : x - √x ≤ (x ^ (1 + θ) - x) / (2 * θ) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [zero_rpow (by linarith : 1 + θ ≠ 0)]
  have hs : 0 < √x := sqrt_pos.2 hx
  have low : 1 - (√x)⁻¹ ≤ log x / 2 := log_sqrt hx.le ▸ one_sub_inv_le_log_of_pos hs
  have high : θ * log x ≤ x ^ θ - 1 := log_rpow hx θ ▸ log_le_sub_one_of_pos (rpow_pos_of_pos hx θ)
  have e : x - √x = x * (1 - (√x)⁻¹) := by rw [mul_sub, mul_one, ← div_eq_mul_inv, div_sqrt]
  rw [e, le_div_iff₀ (by positivity), rpow_add hx, rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left low (mul_pos hx hθ).le, mul_le_mul_of_nonneg_left high hx.le]

namespace Law

variable (μ : Law Ω) {X : Ω → ℝ}

/-- If a moment of a density is close to 1, the density is close to 1 in Hellinger distance. -/
theorem one_sub_ex_sqrt_le (h0 : ∀ ω, 0 ≤ X ω) (h1 : μ.ex X = 1) {θ : ℝ} (hθ : 0 < θ) :
    1 - (μ.ex fun ω => √(X ω)) ≤ ((μ.ex fun ω => X ω ^ (1 + θ)) - 1) / (2 * θ) := by
  have := μ.ex_mono fun ω => (sub_sqrt_le (h0 ω) hθ).trans_eq (div_eq_inv_mul ..)
  rwa [ex_const_mul, ex_sub, ex_sub, h1, ← div_eq_inv_mul] at this

theorem one_le_ex_rpow (h0 : ∀ ω, 0 ≤ X ω) (h1 : μ.ex X = 1) {α : ℝ} (hα : 1 ≤ α) : 1 ≤ μ.ex fun ω => X ω ^ α := by
  have := μ.ex_mono fun ω => one_add_mul_self_le_rpow_one_add (s := X ω - 1) (by linarith [h0 ω]) hα
  simpa [ex_add, ex_const_mul, ex_sub, h1] using this

theorem ex_rpow_le_one (h0 : ∀ ω, 0 ≤ X ω) (h1 : μ.ex X = 1) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (μ.ex fun ω => X ω ^ θ) ≤ 1 := by
  have := μ.ex_mono fun ω => rpow_one_add_le_one_add_mul_self (s := X ω - 1) (by linarith [h0 ω]) hθ hθ'
  simpa [ex_add, ex_const_mul, ex_sub, h1] using this

end Law

end Pke
