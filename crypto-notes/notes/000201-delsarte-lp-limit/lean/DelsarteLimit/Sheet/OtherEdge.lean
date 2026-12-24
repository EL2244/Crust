import DelsarteLimit.Sheet.Edges

/-! # The pairs along the opposite edge, and on the cut

The MacWilliams substitution turns the values of a pair on its own edge into those of the other pair there. The
inequalities of `Falling.lean` then show that the light terms of the other side decrease along that edge. On the cut
each of the functions has a constant phase, which is what lets us fold the ring in half. -/

open Set Real

namespace DelsarteLimit.Construction

variable {σ θ x : ℝ} {q : ℂ} {e : Edge}

/-! ## The opposite edge -/

/-- The squared moduli of the other side's pair at a point of the edge `e`. -/
theorem other_pair_on_edge (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (e.maxFreq σ)) {w c : ℝ}
    (hw : edgeWeight (modulus σ) e θ = w) (hc : (2 : ℝ) ^ (-sideRate (modulus σ) e) = c) :
    ‖P₀ (modulus σ) e.other (e.path θ)‖ ^ 2 = c ^ 2 * (1 - 2 * w * (1 - w) * (1 - cos θ)) ∧
    ‖P₁ (modulus σ) e.other (e.path θ)‖ ^ 2 = c ^ 2 * (1 - 2 * w * (1 - w) * (1 + cos θ)) := by
  obtain ⟨u, norm, h₀, h₁⟩ := pair_on_edge hσ hθ
  have angle : -((e.dir : ℂ) * θ) = (-(e.dir * θ) : ℝ) := by push_cast; rfl
  have re : (Complex.exp (-(e.dir * θ) * Complex.I)).re = cos θ := by
    rw [angle, Complex.exp_ofReal_mul_I_re]
    cases e <;> simp [Edge.dir]
  have im : (Complex.exp (-(e.dir * θ) * Complex.I)).im ^ 2 = 1 - cos θ ^ 2 := by
    rw [← Complex.sq_norm_sub_sq_re, re, angle, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [P₀_other, P₁_other, h₀, h₁, hw, hc, ← mul_add u, ← mul_sub u]
  generalize Complex.exp (-(e.dir * θ) * Complex.I) = z at re im
  simp only [norm_mul, norm, one_mul, mul_pow, Complex.sq_norm]
  constructor <;> simp [Complex.normSq_apply, re] <;> linear_combination c ^ 2 * w ^ 2 * im

/-- The two inequalities of `Falling.lean` in one form. -/
private theorem falls (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (e.maxFreq σ)) {w : ℝ}
    (hw : edgeWeight (modulus σ) e θ = w) :
    2 * w * (1 - w) * cos θ ≤ (1 - 2 * sideDist (modulus σ) e.other) * (1 - 2 * w * (1 - w)) := by
  have hk := modulus_mem hσ
  have nonneg : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], (freq_mem hθ).2⟩
  subst hw
  cases e
  · exact falls_on_inner hk nonneg
      ⟨(mul_le_of_le_one_left nonneg hk.2).trans (cos_le_Δ (Ioc_subset_Icc_self hk) θ), Δ_le_one _ _⟩
  · have := falls_on_outer hk (sqrt_nonneg (modulus σ ^ 2 - sin θ ^ 2)) ⟨nonneg, cos_le_one θ⟩
      (by rw [sq_sqrt (sub_nonneg.2 (sin_sq_le_modulus hσ hθ)), cos_sq']; ring)
    simp only [edgeWeight, Edge.other, sideDist]
    linarith

theorem sideDist_mem {k : ℝ} (hk : k ∈ Ioc 0 1) : ∀ e, sideDist k e ∈ Ioo 0 (1 / 2)
  | .inner => ⟨(J_pos hk zero_le_one).trans_eq (J_one hk),
      (alpha_le hk).trans_lt (by linarith [(pow_le_one₀ hk.1.le hk.2 : k ^ 2 ≤ 1)])⟩
  | .outer => ⟨show 0 < beta k by linarith [one_sub_two_beta_le hk, hk.2],
      show beta k < _ by linarith [S_self hk, S_pos hk hk.1]⟩

private theorem log_norm_of_sq {z : ℂ} {c y : ℝ} (hc : 0 < c) (ne : 0 < ‖z‖) (h : ‖z‖ ^ 2 = c ^ 2 * y) :
    0 < y ∧ log ‖z‖ = log c + log y / 2 := by
  have hy : 0 < y := pos_of_mul_pos_right (h ▸ pow_pos ne 2) (sq_nonneg c)
  have := congrArg log h
  rw [log_mul (by positivity) hy.ne', log_pow, log_pow] at this
  exact ⟨hy, by push_cast at this; linarith⟩

/-- Along the edge `e`, the light terms of the other side decrease. -/
theorem antitoneOn_height (hσ : σ ∈ Ioc 0 1) (hx : x ∈ Icc 0 (sideDist (modulus σ) e.other)) :
    AntitoneOn
      (fun θ => (1 - x) * log ‖P₀ (modulus σ) e.other (e.path θ)‖ + x * log ‖P₁ (modulus σ) e.other (e.path θ)‖)
      (Icc 0 (e.maxFreq σ)) := by
  have hk := modulus_mem hσ
  -- Write the two logarithms in terms of the weight and the frequency.
  obtain ⟨c, pos, hc⟩ : ∃ c > 0, (2 : ℝ) ^ (-sideRate (modulus σ) e) = c := ⟨_, rpow_pos_of_pos two_pos _, rfl⟩
  have ne₁ {θ : ℝ} (hθ : θ ∈ Icc 0 (e.maxFreq σ)) := norm_pos_iff.2 (P₁_ne_zero hk e.other (e.path_mem_quarter hθ))
  have first {θ : ℝ} (hθ : θ ∈ Icc 0 (e.maxFreq σ)) := log_norm_of_sq pos
    ((ne₁ hθ).trans_le (norm_P₁_le hσ _ (e.path_mem_quarter hθ))) (other_pair_on_edge hσ hθ rfl hc).1
  have second {θ : ℝ} (hθ : θ ∈ Icc 0 (e.maxFreq σ)) := log_norm_of_sq pos (ne₁ hθ) (other_pair_on_edge hσ hθ rfl hc).2
  -- From `a` to `b` the weight rises within `[0, 1/2]`, and the cosine falls.
  intro a ha b hb le
  have mono := (strictMonoOn_edgeWeight hσ e).monotoneOn
  have low : 0 ≤ edgeWeight (modulus σ) e a :=
    ((sideDist_mem hk e).1.le.trans (edgeWeight_zero hk e).ge).trans (mono ⟨le_rfl, ha.1.trans ha.2⟩ ha ha.1)
  have middle := mono ha hb le
  have high := edgeWeight_le hk b e
  have cos_nonneg : 0 ≤ cos b := cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, pi_pos], (freq_mem hb).2⟩
  have cos_le : cos b ≤ cos a := cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith [(freq_mem hb).2, pi_pos]) le
  have light := (falls hσ ha rfl).trans (mul_le_mul_of_nonneg_right (show _ ≤ 1 - 2 * x by linarith [hx.2])
    (by linarith [sq_nonneg (1 - 2 * edgeWeight (modulus σ) e a)]))
  have := height_falls (x := x) ⟨hx.1, by linarith [hx.2, (sideDist_mem hk e.other).2]⟩
    (mul_nonneg (mul_nonneg zero_le_two low) (by linarith)) (by nlinarith only [middle, high])
    cos_nonneg cos_le (cos_le_one a) (second ha).1 (second hb).1 light
  simp only [(first ha).2, (first hb).2, (second ha).2, (second hb).2]
  linarith

/-! ## The cut -/

/-- After the constant phase of `e^φ` is taken out, `1 - J` is real on the cut and `φ'` is imaginary. -/
theorem pair_on_cut (hσ : σ ∈ Ioc 0 1) (hq : q ∈ cut σ) :
    (P₀ (modulus σ) .inner q * Complex.exp (-(φ (modulus σ) Complex.I).im * Complex.I)).im = 0 ∧
    (P₁ (modulus σ) .inner q * Complex.exp (-(φ (modulus σ) Complex.I).im * Complex.I)).re = 0 := by
  have real (F : ℂ) :
      scale (modulus σ) .inner * Complex.exp (φ (modulus σ) q) * F * Complex.exp (-(φ (modulus σ) q).im * Complex.I) =
      (scale (modulus σ) .inner * exp (φ (modulus σ) q).re : ℝ) * F := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, eq_add_neg_of_add_eq (Complex.re_add_im (φ (modulus σ) q)),
      Complex.exp_add, neg_mul]
    ring
  obtain ⟨y, -, eq⟩ := φ'_on_cut hσ hq.2
  rw [← eq_mul_I hq.1] at eq
  rw [← im_φ_cut hσ hq, P₀, P₁, real, real, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  simp [F₀, F₁, eq, hq.1]

end DelsarteLimit.Construction
