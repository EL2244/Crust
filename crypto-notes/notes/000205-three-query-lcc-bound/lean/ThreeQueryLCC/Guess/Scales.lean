import Shared.LinearAlgebra.Derivative

/-!
# Integrating over all scales

The paper proves Lemma 9.2 with imaginary powers of density matrices and a contour integral. We use resolvents instead,
so that everything stays real. The only analysis that remains is the integral `∫₀^∞ h(s) ds/s` of a few rational
functions, and what matters about it is that it does not change when `s` is rescaled.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Filter MeasureTheory Real Set Topology

/-- `∫₀^∞ h(s) ds/s = I`. -/
structure HasIntegral (h : ℝ → ℝ) (I : ℝ) : Prop where
  integrable : IntegrableOn (fun s => h s / s) (Ioi 0)
  integral_eq : ∫ s in Ioi 0, h s / s = I

namespace HasIntegral

variable {g h : ℝ → ℝ} {I J : ℝ}

theorem congr (hg : HasIntegral g I) (e : ∀ s > 0, g s = h s) (e' : I = J) : HasIntegral h J :=
  have same : EqOn (fun s => g s / s) (fun s => h s / s) (Ioi 0) := fun s hs => congrArg (· / s) (e s hs)
  ⟨hg.integrable.congr_fun same measurableSet_Ioi,
    by rw [← setIntegral_congr_fun measurableSet_Ioi same, hg.integral_eq, e']⟩

theorem add (hg : HasIntegral g I) (hh : HasIntegral h J) : HasIntegral (fun s => g s + h s) (I + J) where
  integrable := by simpa only [add_div] using hg.integrable.fun_add hh.integrable
  integral_eq := by simp only [add_div, integral_add hg.integrable hh.integrable, hg.integral_eq, hh.integral_eq]

theorem const_mul (hg : HasIntegral g I) (c : ℝ) : HasIntegral (fun s => c * g s) (c * I) where
  integrable := by simpa only [IntegrableOn, mul_div_assoc] using hg.integrable.const_mul c
  integral_eq := by simp only [mul_div_assoc, integral_const_mul, hg.integral_eq]

theorem sub (hg : HasIntegral g I) (hh : HasIntegral h J) : HasIntegral (fun s => g s - h s) (I - J) :=
  (hg.add (hh.const_mul (-1))).congr (fun _ _ => by ring) (by ring)

theorem sum {ι : Type} [Fintype ι] {g : ι → ℝ → ℝ} {I : ι → ℝ} (hg : ∀ i, HasIntegral (g i) (I i)) :
    HasIntegral (fun s => ∑ i, g i s) (∑ i, I i) where
  integrable := by simpa only [IntegrableOn, Finset.sum_div] using integrable_finsetSum _ fun i _ => (hg i).integrable
  integral_eq := by simp only [Finset.sum_div, integral_finsetSum _ fun i _ => (hg i).integrable, (hg _).integral_eq]

theorem nonneg (hg : HasIntegral g I) (h0 : ∀ s > 0, 0 ≤ g s) : 0 ≤ I :=
  hg.integral_eq ▸ setIntegral_nonneg measurableSet_Ioi fun s hs => div_nonneg (h0 s hs) (le_of_lt hs)

theorem mono (hg : HasIntegral g I) (hh : HasIntegral h J) (le : ∀ s > 0, g s ≤ h s) : I ≤ J :=
  sub_nonneg.1 ((hh.sub hg).nonneg fun s hs => sub_nonneg.2 (le s hs))

/-- The integral is invariant under rescaling. -/
theorem rescale (hg : HasIntegral g I) {c : ℝ} (hc : 0 < c) : HasIntegral (fun s => g (c * s)) I := by
  have e (s : ℝ) : g (c * s) / s = c * (g (c * s) / (c * s)) := by rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
  constructor <;> simp only [e]
  · exact ((integrableOn_Ioi_comp_mul_left_iff (fun s => g s / s) 0 hc).2 (by simpa using hg.integrable)).const_mul c
  · simpa [integral_const_mul, hg.integral_eq] using integral_comp_mul_left_Ioi' (fun s => g s / s) 0 hc

/-- A nonnegative function can be integrated by finding an antiderivative. -/
theorem of_hasDerivAt {G : ℝ → ℝ} (deriv : ∀ s ≥ 0, HasDerivAt G (g s) s) (h0 : ∀ s > 0, 0 ≤ g s)
    (lim : Tendsto G atTop (𝓝 I)) : HasIntegral (fun s => g s * s) (I - G 0) :=
  have same : EqOn g (fun s => g s * s / s) (Ioi 0) := fun _ hs => (mul_div_cancel_right₀ _ (ne_of_gt hs)).symm
  ⟨(integrableOn_Ioi_deriv_of_nonneg' deriv h0 lim).congr_fun same measurableSet_Ioi,
    by rw [← setIntegral_congr_fun measurableSet_Ioi same, integral_Ioi_of_hasDerivAt_of_nonneg' deriv h0 lim]⟩

end HasIntegral

/-! ## Soft steps -/

/-- A soft step, which rises from `0` to `1` at around the scale `s = 1`. -/
def step (s : ℝ) : ℝ := s / (1 + s)

variable {r r' : ℝ}

theorem tendsto_affine_div (a b : ℝ) (hr : 0 < r) :
    Tendsto (fun s => (a + b * s) / (1 + r * s)) atTop (𝓝 (b / r)) := by
  have affine (a b : ℝ) : Tendsto (fun s : ℝ => a * s⁻¹ + b) atTop (𝓝 b) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a).add_const b
  refine ((affine a b).div (affine 1 r) hr.ne').congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
  simp only [Pi.div_apply]
  field_simp

/-- The area between two steps is the distance between them. -/
theorem hasIntegral_step_sub (hr : 0 < r) (hr' : 0 < r') :
    HasIntegral (fun s => step (r * s) - step (r' * s)) (log r - log r') := by
  wlog le : r' ≤ r
  · exact ((this hr' hr (le_of_not_ge le)).const_mul (-1)).congr (fun _ _ => by ring) (by ring)
  have deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun s => log ((1 + r * s) / (1 + r' * s))) ((r - r') / ((1 + r * s) * (1 + r' * s))) s := by
    differentiate
    field
  refine (HasIntegral.of_hasDerivAt deriv (fun s hs => div_nonneg (sub_nonneg.2 le) (by positivity))
    ((tendsto_affine_div 1 r hr').log (by positivity))).congr (fun s hs => ?_) (by simp [log_div hr.ne' hr'.ne'])
  unfold step
  field

/-- The overlap of a falling step with a rising step that comes earlier by the factor `β`. -/
def overlap (β : ℝ) : ℝ := if β = 1 then 1 else β / (β - 1) * log β

theorem hasIntegral_overlap (hr : 0 < r) (hr' : 0 < r') :
    HasIntegral (fun s => (1 - step (r * s)) * step (r' * s)) (overlap (r' / r)) := by
  suffices ∀ β > 0, HasIntegral (fun s => (1 - step s) * step (β * s)) (overlap β) from
    ((this _ (div_pos hr' hr)).rescale hr).congr (fun s _ => by congr 2; field_simp) rfl
  intro β hβ
  unfold overlap
  split_ifs with h
  · have deriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + s) ^ 2) s := by
      differentiate
      ring
    refine (HasIntegral.of_hasDerivAt (I := 1) deriv (fun s hs => by positivity)
      (by simpa using tendsto_affine_div 0 1 one_pos)).congr (fun s hs => ?_) (by simp)
    simp only [h, step]
    field
  · refine ((hasIntegral_step_sub hβ one_pos).const_mul (β / (β - 1))).congr (fun s hs => ?_) (by simp)
    have := sub_ne_zero.2 h
    unfold step
    field_simp
    ring

theorem overlap_sub_overlap_inv {β : ℝ} (hβ : 0 < β) : overlap β - overlap β⁻¹ = log β := by
  by_cases h : β = 1
  · simp [h]
  have := sub_ne_zero.2 h
  have := sub_ne_zero.2 (Ne.symm h)
  rw [overlap, overlap, ite_eq_right h, ite_eq_right (mt inv_eq_one.1 h), log_inv]
  field_simp
  ring

end ThreeQueryLCC.Guess
