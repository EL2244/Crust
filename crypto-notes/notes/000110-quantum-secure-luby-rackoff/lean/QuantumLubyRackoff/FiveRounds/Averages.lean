import QuantumLubyRackoff.Method.Rms

/-! # More inequalities for averages over the key -/

namespace QuantumLubyRackoff.Five
open Matrix Finset Shared.Quantum
variable {K H ι κ : Type} [Fintype ι] [Fintype κ] {keys : Law K} {φ : Ket ι}

/-- The amplitudes `φ` do not depend on the key, so the average can be taken one basis vector at a time. -/
theorem ex_weighted_le {w : K → ι → ℝ} {c : ℝ} (h : ∀ J, φ J ≠ 0 → (keys.ex fun k => w k J) ≤ c) :
    (keys.ex fun k => ∑ J, w k J * ‖φ J‖ ^ 2) ≤ c * normSq φ := by
  rw [Law.ex_sum, normSq, mul_sum]
  refine sum_le_sum fun J _ => ?_
  rw [Law.ex_mul_const]
  by_cases zero : φ J = 0
  · simp [zero]
  · exact mul_le_mul_of_nonneg_right (h J zero) (sq_nonneg _)

/-- Takes square roots in a bound on the mean squared norm, and rounds the constant √C up to `c`. -/
theorem rms_le_mul_sqrt {χ : K → Ket κ} {C u : ℝ} (c : ℝ) (h : (keys.ex fun k => normSq (χ k)) ≤ C * u * normSq φ)
    (root : 0 ≤ c ∧ C ≤ c ^ 2 := by norm_num) (nonneg : 0 ≤ u := by positivity) : rms keys χ ≤ c * √u * ‖φ‖₂ := by
  refine (rms_le_sqrt_mul h).trans (mul_le_mul_of_nonneg_right ?_ (norm₂_nonneg φ))
  rw [Real.sqrt_mul' _ nonneg]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 root) (Real.sqrt_nonneg u)

theorem rms_le_add_add {χ α β γ : K → Ket ι} (h : ∀ k, ‖χ k‖₂ ≤ ‖α k‖₂ + ‖β k‖₂ + ‖γ k‖₂) :
    rms keys χ ≤ rms keys α + rms keys β + rms keys γ := by
  have scalar (k : K) : ‖fun _ : Unit => ((‖α k‖₂ + ‖β k‖₂ : ℝ) : ℂ)‖₂ = ‖α k‖₂ + ‖β k‖₂ := by
    rw [norm₂_eq_sqrt, normSq, Fintype.sum_unique, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (add_nonneg (norm₂_nonneg _) (norm₂_nonneg _))]
  exact (rms_le_add fun k => (scalar k).symm ▸ h k).trans (add_le_add (rms_le_add fun k => (scalar k).le) le_rfl)

/-- Two controlled operators can be compared one value of the control at a time. -/
theorem abs_rms_controlled_sub_le [Fintype H] [DecidableEq H] {S T : K → H → Matrix κ ι ℂ} {ζ : Ket (H × ι)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ w, |(rms keys fun k => S k w *ᵥ fun i => ζ (w, i)) - rms keys fun k => T k w *ᵥ fun i => ζ (w, i)| ≤
      c * ‖fun i => ζ (w, i)‖₂) :
    |(rms keys fun k => controlled (S k) *ᵥ ζ) - rms keys fun k => controlled (T k) *ᵥ ζ| ≤ c * ‖ζ‖₂ := by
  have parts (S : K → H → Matrix κ ι ℂ) :
      (rms keys fun k => controlled (S k) *ᵥ ζ) = ‖fun w => ((rms keys fun k => S k w *ᵥ fun i => ζ (w, i) : ℝ) : ℂ)‖₂ := by
    rw [rms, norm₂_eq_sqrt, normSq]
    simp only [normSq_eq_sum_fst, controlled_mulVec, Law.ex_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, rms_sq]
  rw [parts, parts, ← Real.sqrt_sq hc]
  refine (abs_norm₂_sub_le _ _).trans (norm₂_le_sqrt_mul ?_)
  rw [normSq_eq_sum_fst, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h w) 2

end QuantumLubyRackoff.Five
