import Mathlib

/-! # Computing derivatives

A few rules of differentiation beyond Mathlib's, and the tactic `differentiate`, which applies them all. -/

open Filter Topology

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {f' g' x : 𝕜}

/-- The difference quotients tend to the derivative. -/
theorem HasDerivAt.tendsto_quotient (h : HasDerivAt f f' x) :
    Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 f') :=
  (hasDerivAt_iff_tendsto_slope.1 h).congr (slope_def_field f x)

/-- Carathéodory's form of the definition: `f y = f x + φ y * (y - x)`, where `φ y` tends to `f'`. -/
theorem hasDerivAt_iff_exists_slope :
    HasDerivAt f f' x ↔ ∃ φ : 𝕜 → 𝕜, Tendsto φ (𝓝 x) (𝓝 f') ∧ ∀ y, f y = f x + φ y * (y - x) := by
  refine ⟨fun h => ⟨dslope f x, ?_, fun y => ?_⟩, fun ⟨φ, hφ, e⟩ => hasDerivAt_iff_tendsto_slope.2 ?_⟩
  · rw [← h.deriv, ← dslope_same]
    exact continuousAt_dslope_same.2 h.differentiableAt
  · rw [mul_comm, ← smul_eq_mul, sub_smul_dslope, add_sub_cancel]
  · refine (tendsto_nhdsWithin_of_tendsto_nhds hφ).congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
    rw [slope_def_field, e y, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.2 hy)]

protected theorem HasDerivAt.congr_fun (h : HasDerivAt f f' x) (e : ∀ y, g y = f y) : HasDerivAt g f' x :=
  h.congr_of_eventuallyEq (.of_forall e)

/-- The chain rule, with the composition written out. -/
protected theorem HasDerivAt.fun_comp (x : 𝕜) (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => g (f y)) (g' * f') x :=
  hg.comp x hf

protected theorem HasDerivAt.eval (hf : HasDerivAt f f' x) (p : Polynomial 𝕜) :
    HasDerivAt (fun y => p.eval (f y)) (p.derivative.eval (f x) * f') x :=
  (p.hasDerivAt _).comp x hf

end Field

variable {f : ℝ → ℝ} {f' x : ℝ}

theorem HasDerivAt.tendsto_slope_right (h : HasDerivAt f f' x) :
    Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[>] x) (𝓝 f') :=
  h.tendsto_quotient.mono_left (nhdsGT_le_nhdsNE x)

theorem HasDerivAt.tendsto_slope_left (h : HasDerivAt f f' x) :
    Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[<] x) (𝓝 f') :=
  h.tendsto_quotient.mono_left (nhdsLT_le_nhdsNE x)

/-- A linear approximation with a quadratic error gives the derivative. -/
theorem HasDerivAt.of_abs_le_mul_sq (C : ℝ) (h : ∀ t, |t| ≤ 1 → |f (x + t) - f x - f' * t| ≤ C * t ^ 2) :
    HasDerivAt f f' x := by
  refine hasDerivAt_iff_isLittleO_nhds_zero.2
    ((Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two))
  filter_upwards [Icc_mem_nhds (neg_one_lt_zero (R := ℝ)) one_pos] with t ht
  simpa [mul_comm t] using h t (abs_le.2 ht)

theorem Real.hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x :=
  (((hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_fun tanh_eq_sinh_div_cosh).congr_deriv
    (by rw [← cosh_sq_sub_sinh_sq x]; ring)

protected theorem HasDerivAt.tanh (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => Real.tanh (f y)) (1 / Real.cosh (f x) ^ 2 * f') x :=
  (Real.hasDerivAt_tanh _).comp x hf

theorem HasDerivAt.rpow_const_of_pos {p : ℝ} (hf : HasDerivAt f f' x) (hx : 0 < f x) :
    HasDerivAt (fun y => f y ^ p) (f' * p * f x ^ (p - 1)) x :=
  hf.rpow_const (.inl hx.ne')

/-- Applies the rule of differentiation for the outermost operation. -/
macro "differentiate_step" : tactic => `(tactic| (
  (run_tac guard ((← Lean.Elab.Tactic.getMainTarget).consumeMData.headBeta.isAppOf ``HasDerivAt))
  with_reducible first
  | apply hasDerivAt_const | apply hasDerivAt_id' | apply HasDerivAt.fun_add | apply HasDerivAt.fun_sub
  | apply HasDerivAt.fun_neg | apply HasDerivAt.const_mul | apply HasDerivAt.mul_const | apply HasDerivAt.fun_mul
  | apply HasDerivAt.div_const | apply HasDerivAt.fun_div | apply HasDerivAt.fun_inv | apply HasDerivAt.fun_pow
  | apply HasDerivAt.rpow_const_of_pos | apply HasDerivAt.const_rpow | apply HasDerivAt.rpow | apply HasDerivAt.exp
  | apply HasDerivAt.log | apply HasDerivAt.sqrt | apply HasDerivAt.sin | apply HasDerivAt.cos | apply HasDerivAt.sinh
  | apply HasDerivAt.cosh | apply HasDerivAt.tanh | apply HasDerivAt.cexp | apply HasDerivAt.clog
  | apply HasDerivAt.eval | (apply HasDerivAt.fun_sum; intro _ _) | assumption))

/-- On a goal `HasDerivAt (fun y => …) d x`, over `ℝ` or `ℂ`, computes the derivative by the rules of differentiation and
the hypotheses. It leaves the side conditions that `assumption` and `positivity` do not settle, and last the equation
between the result and `d`. -/
macro "differentiate" : tactic => `(tactic| focus (
  apply HasDerivAt.congr_deriv
  focus ((repeat' differentiate_step); all_goals try first | (with_reducible assumption) | positivity)))
