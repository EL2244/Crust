import Mathlib

/-!
# Cauchy's estimate and the Schwarz lemma, for polynomials

These are the forms in which we use the two facts: in terms of coefficients, and of divisibility by a power of the
variable. Cauchy's estimate extends to a polydisc one variable at a time.
-/

namespace ThresholdCircuits.LowerBounds

open Metric

section
open Polynomial

variable {q : ℂ[X]} {B : ℝ}

/-- Cauchy's estimate on a disc of radius `ρ`. -/
theorem cauchy {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ u, ‖u‖ ≤ ρ → ‖q.eval u‖ ≤ B) (j : ℕ) : ‖q.coeff j‖ * ρ ^ j ≤ B := by
  have formal : iteratedDeriv j (q.eval ·) = ((derivative^[j] q).eval ·) := by
    induction j with
    | zero => simp
    | succ j ih => funext u; rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply', Polynomial.deriv]
  have le := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ q.differentiable.diffContOnCl
    fun u hu => h u (mem_sphere_zero_iff_norm.1 hu).le
  rw [← le_div_iff₀ (pow_pos hρ j)]
  simpa [formal, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, Nat.descFactorial_self, mul_div_assoc,
    j.factorial_pos] using le

/-- The Schwarz lemma for a zero of order `m`, by the maximum principle. -/
theorem schwarz {m : ℕ} (h : ∀ u, ‖u‖ ≤ 1 → ‖q.eval u‖ ≤ B) (zero : X ^ m ∣ q) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖q.eval u‖ ≤ ‖u‖ ^ m * B := by
  obtain ⟨r, rfl⟩ := zero
  simp only [eval_mul, eval_pow, eval_X, norm_mul, norm_pow] at h ⊢
  gcongr
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 1) isBounded_ball r.differentiable.diffContOnCl
    (fun z hz => ?_) (by simpa [closure_ball])
  simpa [mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hz)] using h z

end

open MvPolynomial in
/-- Cauchy's estimate on the unit polydisc. -/
theorem cauchy_polydisc {σ : Type} [Finite σ] {p : MvPolynomial σ ℂ} {B : ℝ}
    (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖eval z p‖ ≤ B) (s : σ →₀ ℕ) : ‖p.coeff s‖ ≤ B := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [← coeff_rename_mapDomain _ e.symm.injective]
    exact ih (fun z hz => by rw [eval_rename]; exact h _ fun _ => hz _) _
  | h_empty =>
    rw [eq_C_of_isEmpty p] at h
    simpa [Subsingleton.elim s 0] using h 0
  | h_option ih =>
    rw [← optionEquivLeft_coeff_some_coeff_none]
    refine ih (fun z hz => ?_) _
    simpa using cauchy (q := (optionEquivLeft ℂ _ p).map (eval z)) one_pos
      (fun u hu => by rw [← optionEquivLeft_elim_eval]; exact h _ (Option.rec hu hz)) (s none)

end ThresholdCircuits.LowerBounds
