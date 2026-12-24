import DelsarteLimit.Sheet.Pairs
import DelsarteLimit.Curve.Rate

/-! # The pairs along the edges (the first two parts of Proposition 7.1)

A point of an edge stands for a frequency `θ` and a weight `w`, which is `J` on the inner edge and `(1 - S) / 2` on the
outer. The weight rises with `θ` from the limiting distance. The pair of that edge has moduli `1 - w` and `w` there,
which is how the sheet touches its ceiling. -/

noncomputable section

open Set Real

namespace DelsarteLimit.Construction

/-- The weight that goes with the frequency `θ`. -/
def edgeWeight (k : ℝ) : Edge → ℝ → ℝ
  | .inner, θ => J k (Δ k θ)
  | .outer, θ => (1 - S k √(k ^ 2 - sin θ ^ 2)) / 2

variable {k σ θ : ℝ} {q : ℂ} {e : Edge}

/-- The constant value on the circle is given by the paper's integral for the rate. -/
theorem re_φ_eq_rate (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (norm : ‖q‖ = 1) : (φ k q).re = rate k * log 2 := by
  have deriv (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt (fun y : ℝ => (φ k y).re) (realSlope k x) x := by
    simpa only [φ'_ofReal, Complex.ofReal_re] using
      (hasDerivAt_φ hk (ofReal_mem_domain hk hx.1)).real_of_complex
  rw [re_φ_circle hk hq norm]
  simpa [φ_zero] using sub_eq_rate hk (HasDerivAt.continuousOn deriv) fun x hx => deriv x (Ioo_subset_Icc_self hx)

theorem freq_mem (hθ : θ ∈ Icc 0 (e.maxFreq σ)) : θ ∈ Icc 0 (π / 2) := ⟨hθ.1, hθ.2.trans e.maxFreq_le⟩

theorem sin_freq_nonneg (hθ : θ ∈ Icc 0 (e.maxFreq σ)) : 0 ≤ sin θ :=
  sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [(freq_mem hθ).2, pi_pos])

theorem sin_maxFreq (hσ : σ ∈ Ioc 0 1) : sin (Edge.outer.maxFreq σ) = modulus σ :=
  sin_arcsin (x := modulus σ) (by linarith [(modulus_mem hσ).1]) (modulus_mem hσ).2

theorem sin_sq_le_modulus (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (Edge.outer.maxFreq σ)) : sin θ ^ 2 ≤ modulus σ ^ 2 :=
  pow_le_pow_left₀ (sin_freq_nonneg hθ)
    ((sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) Edge.outer.maxFreq_le hθ.2).trans_eq
      (sin_maxFreq hσ)) 2

private theorem tan_half_mem_slit (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (Edge.outer.maxFreq σ)) : tan (θ / 2) ∈ Icc 0 σ :=
  ⟨(Edge.tan_half_mem (freq_mem hθ)).1, (Edge.strictMonoOn_tan_half.monotoneOn (freq_mem hθ)
    ⟨hθ.1.trans hθ.2, Edge.outer.maxFreq_le⟩ hθ.2).trans_eq (Edge.tan_half_maxFreq hσ)⟩

/-- On the inner edge the weight is `J = q φ'`. -/
private theorem φ'_on_inner (hk : k ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (Edge.inner.maxFreq σ)) :
    Edge.inner.path θ * φ' k (Edge.inner.path θ) = edgeWeight k .inner θ := by
  rw [J_on_circle hk (Edge.inner.path_mem_quarter hθ) (Complex.norm_exp_ofReal_mul_I θ), Edge.path,
    Complex.exp_ofReal_mul_I_im]
  rfl

/-- On the outer edge the weight is `(1 - S) / 2`, where `S = q + (1 - q²) φ'`. -/
private theorem φ'_on_outer (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (Edge.outer.maxFreq σ)) :
    (1 - (Edge.outer.path θ + (1 - Edge.outer.path θ ^ 2) * φ' (modulus σ) (Edge.outer.path θ))) / 2 =
      edgeWeight (modulus σ) .outer θ := by
  rw [Edge.path,
    φ'_on_slit (modulus_mem hσ) (Edge.tan_half_mem (freq_mem hθ)) (radical_on_slit hσ (tan_half_mem_slit hσ hθ)),
    S_of_slit_value, ← sin_eq_two_mul_tan_half_div_one_add_tan_half_sq, edgeWeight]
  push_cast
  rfl

/-! ## The weight -/

private theorem continuousOn_edge_path (e : Edge) : ContinuousOn e.path (Icc 0 (e.maxFreq σ)) := by
  cases e
  · exact Continuous.continuousOn (f := fun θ : ℝ => Complex.exp (θ * Complex.I)) (by fun_prop)
  · have : ContinuousOn (fun θ => tan (θ / 2)) (Icc 0 (Edge.outer.maxFreq σ)) :=
      continuousOn_tan.comp' (by fun_prop) fun _ hθ => (Edge.cos_half_pos (freq_mem hθ)).ne'
    exact (Complex.continuous_ofReal.comp_continuousOn this).mul continuousOn_const

/-- The weight is continuous up to the top of the edge, because `φ'` is. -/
theorem continuousOn_edgeWeight (hσ : σ ∈ Ioc 0 1) (e : Edge) :
    ContinuousOn (edgeWeight (modulus σ) e) (Icc 0 (e.maxFreq σ)) := by
  have path := continuousOn_edge_path (σ := σ) e
  have value := (continuousOn_φ' (modulus_mem hσ)).comp path fun _ => e.path_mem_quarter
  have one : ContinuousOn (fun _ : ℝ => (1 : ℂ)) (Icc 0 (e.maxFreq σ)) := continuousOn_const
  cases e
  · exact (Complex.continuous_re.comp_continuousOn (path.mul value)).congr fun θ hθ =>
      (congrArg Complex.re (φ'_on_inner (modulus_mem hσ) hθ)).symm
  · have S := path.add ((one.sub (path.pow 2)).mul value)
    exact (Complex.continuous_re.comp_continuousOn ((one.sub S).div_const 2)).congr fun θ hθ =>
      (congrArg Complex.re (φ'_on_outer hσ hθ)).symm

/-- The weight rises strictly with the frequency. This is why the spacing of the ripples drifts. -/
theorem strictMonoOn_edgeWeight (hσ : σ ∈ Ioc 0 1) (e : Edge) :
    StrictMonoOn (edgeWeight (modulus σ) e) (Icc 0 (e.maxFreq σ)) := by
  intro a ha b hb lt
  have hk := modulus_mem hσ
  have sine : sin a ^ 2 < sin b ^ 2 := pow_lt_pow_left₀
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, pi_pos]) (freq_mem hb).2 lt) (sin_freq_nonneg ha) two_ne_zero
  cases e
  · refine strictAntiOn_J hk (Δ_nonneg _ _) (Δ_nonneg _ _) (lt_of_pow_lt_pow_left₀ 2 (Δ_nonneg _ _) ?_)
    simp only [Δ_sq (Ioc_subset_Icc_self hk)]
    linarith [mul_lt_mul_of_pos_left sine (pow_pos hk.1 2)]
  · have := strictMonoOn_S hk (sqrt_nonneg _) (sqrt_nonneg _)
      (sqrt_lt_sqrt (sub_nonneg.2 (sin_sq_le_modulus hσ hb)) (sub_lt_sub_left sine _))
    simp only [edgeWeight]
    linarith

theorem edgeWeight_zero (hk : k ∈ Ioc 0 1) : ∀ e, edgeWeight k e 0 = sideDist k e
  | .inner => by simp [edgeWeight, Δ, J_one hk, sideDist]
  | .outer => by simp [edgeWeight, sqrt_sq hk.1.le, S_self hk, sideDist]

theorem edgeWeight_inner_top (k σ : ℝ) : edgeWeight k .inner (Edge.inner.maxFreq σ) = topWeight k := by
  rw [edgeWeight, Edge.maxFreq, Δ, sin_pi_div_two, one_pow, mul_one, J_complementary]

theorem edgeWeight_outer_top (hσ : σ ∈ Ioc 0 1) : edgeWeight (modulus σ) .outer (Edge.outer.maxFreq σ) = 1 / 2 := by
  rw [edgeWeight, sin_maxFreq hσ, sub_self, sqrt_zero, S_zero, sub_zero]

theorem edgeWeight_le (hk : k ∈ Ioc 0 1) (θ : ℝ) : ∀ e, edgeWeight k e θ ≤ 1 / 2
  | .inner => J_le_half hk (Δ_nonneg k θ)
  | .outer => by
    have := (strictMonoOn_S hk).monotoneOn (le_refl (0 : ℝ)) (sqrt_nonneg _) (sqrt_nonneg (k ^ 2 - sin θ ^ 2))
    rw [S_zero] at this
    rw [edgeWeight]
    linarith

/-! ## The sheet touches the ceiling -/

/-- On the circle, the common factor of the inner pair has modulus `1`. -/
private theorem norm_scale_mul_exp (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (norm : ‖q‖ = 1) :
    ‖scale k .inner * Complex.exp (φ k q)‖ = 1 := by
  rw [norm_mul, Complex.norm_of_nonneg (scale_pos _ _).le, Complex.norm_exp, re_φ_eq_rate hk hq norm, scale,
    rpow_def_of_pos two_pos, ← exp_add, ← exp_zero]
  congr 1
  ring

/-- At the point `q = i tan (θ / 2)` of the slit, `(1 + q) / (1 - q) = e^(iθ)`. -/
private theorem one_sub_path_mul_exp (hθ : θ ∈ Icc 0 (π / 2)) :
    (1 - Edge.outer.path θ) * Complex.exp (θ * Complex.I) = 1 + Edge.outer.path θ := by
  have sine := sin_two_mul (θ / 2)
  have cosine := cos_two_mul' (θ / 2)
  have circle := sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at sine cosine
  rw [← tan_mul_cos (Edge.cos_half_pos hθ).ne'] at sine cosine circle
  rw [Edge.path]
  generalize tan (θ / 2) = s at sine cosine circle ⊢
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sine, cosine]
  · linear_combination circle
  · linear_combination s * circle

/-- On its own edge, a pair is `(1 - w, w e^(∓iθ))` up to a common phase. -/
theorem pair_on_edge (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (e.maxFreq σ)) : ∃ u : ℂ, ‖u‖ = 1 ∧
    P₀ (modulus σ) e (e.path θ) = u * (1 - edgeWeight (modulus σ) e θ) ∧
    P₁ (modulus σ) e (e.path θ) = u * (edgeWeight (modulus σ) e θ * Complex.exp (-(e.dir * θ) * Complex.I)) := by
  have hk := modulus_mem hσ
  cases e
  · -- On the circle the phase is `e^φ / 2^R`.
    have turn : Edge.inner.path θ * Complex.exp (-(Edge.inner.dir * θ) * Complex.I) = 1 := by
      simp [Edge.path, Edge.dir, ← Complex.exp_add]
    refine ⟨_, norm_scale_mul_exp hk (Edge.inner.path_mem_quarter hθ) (Complex.norm_exp_ofReal_mul_I θ), ?_, ?_⟩
    · rw [P₀, F₀, φ'_on_inner hk hθ]
    · rw [P₁, F₁, ← φ'_on_inner hk hθ, mul_right_comm (Edge.inner.path θ), turn, one_mul]
  · -- On the slit the phase is `e^φ / (1 + q)`.
    have value := φ'_on_outer hσ hθ
    have ne : 1 + Edge.outer.path θ ≠ 0 := Complex.ne_zero_of_re_pos (by simp [Edge.path, -Complex.ofReal_tan])
    have norm : (φ (modulus σ) (Edge.outer.path θ)).re = log ‖1 + Edge.outer.path θ‖ :=
      re_φ_slit hσ (tan_half_mem_slit hσ hθ)
    have turn := one_sub_path_mul_exp (freq_mem hθ)
    rw [show -((Edge.outer.dir : ℂ) * θ) = θ by simp [Edge.dir]]
    generalize Edge.outer.path θ = q at value ne norm turn ⊢
    refine ⟨Complex.exp (φ (modulus σ) q) / (1 + q), ?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_exp, norm, exp_log (norm_pos_iff.2 ne), div_self (norm_ne_zero_iff.2 ne)]
    · rw [P₀, F₀, scale, ← value, div_mul_eq_mul_div, eq_div_iff ne]
      push_cast
      ring
    · rw [P₁, F₁, scale, ← value, div_mul_eq_mul_div (Complex.exp _), eq_div_iff ne]
      push_cast
      linear_combination (-(Complex.exp (φ (modulus σ) q) * (1 - (1 + q) * φ' (modulus σ) q) / 2)) * turn

end DelsarteLimit.Construction
