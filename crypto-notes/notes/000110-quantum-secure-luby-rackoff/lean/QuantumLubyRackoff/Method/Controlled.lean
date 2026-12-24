import QuantumLubyRackoff.Method.Rms

/-! # An error with two terms

For four rounds, the error at one query point has a second term that is not proportional to the norm of the state. -/

namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum
variable {K H ι κ : Type} [Fintype H] [DecidableEq H] [Fintype ι] [Fintype κ] {keys : Law K}

theorem rms_controlled_le_add {T : K → H → Matrix κ ι ℂ} {ζ : Ket (H × ι)} {c : ℝ} {e : H → ℝ} (hc : 0 ≤ c)
    (h : ∀ w, (rms keys fun k => T k w *ᵥ fun i => ζ (w, i)) ≤ c * ‖fun i => ζ (w, i)‖₂ + e w) :
    (rms keys fun k => controlled (T k) *ᵥ ζ) ≤ c * ‖ζ‖₂ + √(∑ w, e w ^ 2) := by
  have minkowski := norm₂_add_le (fun w => ((c * ‖fun i => ζ (w, i)‖₂ : ℝ) : ℂ)) fun w => (e w : ℂ)
  have real (x : H → ℝ) : ‖fun w => (x w : ℂ)‖₂ = √(∑ w, x w ^ 2) := by simp [norm₂_eq_sqrt, normSq]
  simp only [Pi.add_def, ← Complex.ofReal_add, real, mul_pow, norm₂_sq] at minkowski
  rw [← mul_sum, ← normSq_eq_sum_fst, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, ← norm₂_eq_sqrt] at minkowski
  refine (Real.sqrt_le_sqrt ?_).trans minkowski
  simp only [normSq_eq_sum_fst, controlled_mulVec, Law.ex_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← rms_sq]
  exact pow_le_pow_left₀ (rms_nonneg _ _) (h w) 2

end QuantumLubyRackoff
