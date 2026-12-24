import DelsarteLimit.Sheet.Properties
import DelsarteLimit.Sheet.Quarter
import DelsarteLimit.Sheet.Radical
import Shared.ComplexAnalysis.Maximum

/-! # A polynomial that is under both ceilings is under the sheet

This is the counterpart of Lemma 7.4 for a `DualSheet`. Its ceilings are `R log 2` on the unit circle and `log |1 + q|`
on the imaginary axis, and the sheet `Re φ` meets them on the circle and on the slit. So the claim is the maximum
principle for `f e^(-N φ)` on the slit disc.

We work on the quarter disc only. The even and odd parts of `f` have constant phases on the cut, and a bounded factor
makes their products with `e^(-N φ)` real there. It remains to prove a maximum principle for functions that are bounded
on the two edges and real on the rest of the boundary. -/

open Set Filter Topology Real ComplexConjugate

namespace DelsarteLimit

/-! ## A maximum principle on the quarter disc -/

/-- An inequality between continuous functions extends from the interior to the boundary. -/
theorem le_of_openQuarter {u v : ℂ → ℝ} {q : ℂ} (hq : q ∈ quarter) (hu : ContinuousOn u quarter)
    (hv : ContinuousAt v q) (h : ∀ᶠ z in 𝓝 q, z ∈ openQuarter → u z ≤ v z) : u q ≤ v q :=
  have := mem_closure_iff_nhdsWithin_neBot.1 (quarter_subset_closure hq)
  le_of_tendsto_of_tendsto ((hu q hq).mono openQuarter_subset_quarter) hv.continuousWithinAt
    (eventually_nhdsWithin_iff.2 h)

variable {g : ℂ → ℂ} {K : ℝ}

/-- `g` is holomorphic in the quarter disc. At each boundary point, either `|g| ≤ K`, or the point is on an axis and `g`
is real. -/
structure RealOrBounded (g : ℂ → ℂ) (K : ℝ) : Prop where
  continuousOn : ContinuousOn g quarter
  differentiableOn : DifferentiableOn ℂ g halfDisc
  boundary : ∀ q ∈ quarter, q ∉ openQuarter → ‖g q‖ ≤ K ∨ (q ^ 2).im = 0 ∧ (g q).im = 0

namespace RealOrBounded

/-- The imaginary part is bounded on the whole boundary, and so inside. -/
theorem abs_im_le (h : RealOrBounded g K) (hK : 0 ≤ K) : ∀ q ∈ quarter, |(g q).im| ≤ K := by
  have hol : DifferentiableOn ℂ g openQuarter := h.differentiableOn.mono inter_subset_left
  have edge (q : ℂ) (hq : q ∈ quarter) (out : q ∉ openQuarter) : |(g q).im| ≤ K :=
    (h.boundary q hq out).elim (Complex.abs_im_le_norm _).trans fun e => by rwa [e.2, abs_zero]
  intro q hq
  exact abs_le.2 ⟨neg_le.1 (hol.neg.im_le_of_boundary isOpen_openQuarter openQuarter_subset_quarter isCompact_quarter
      h.continuousOn.neg (fun z hz out => neg_le.1 (abs_le.1 (edge z hz out)).1) q hq),
    hol.im_le_of_boundary isOpen_openQuarter openQuarter_subset_quarter isCompact_quarter h.continuousOn
      (fun z hz out => (abs_le.1 (edge z hz out)).2) q hq⟩

theorem pow (h : RealOrBounded g K) (n : ℕ) : RealOrBounded (fun q => g q ^ n) (K ^ n) := by
  refine ⟨h.continuousOn.pow n, h.differentiableOn.pow n,
    fun q hq out => (h.boundary q hq out).imp (fun le => ?_) fun e => ⟨e.1, ?_⟩⟩
  · rw [norm_pow]; gcongr
  · induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih, e.2]

theorem sq_mul (h : RealOrBounded g K) : RealOrBounded (fun q => q ^ 2 * g q) K := by
  refine ⟨(continuousOn_id.pow 2).mul h.continuousOn, (differentiableOn_id.pow 2).mul h.differentiableOn,
    fun q hq out => (h.boundary q hq out).imp (fun le => ?_) fun e => ⟨e.1, ?_⟩⟩
  · rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.2.2)).trans le
  · rw [Complex.mul_im, e.1, e.2]; ring

/-- The imaginary parts of `g` and of `q² g` together determine `g`. -/
theorem norm_mul_le (h : RealOrBounded g K) (hK : 0 ≤ K) {q : ℂ} (hq : q ∈ quarter) :
    ‖g q‖ * |(q ^ 2).im| ≤ 3 * K := by
  have h₁ := h.abs_im_le hK q hq
  have h₂ := h.sq_mul.abs_im_le hK q hq
  have sq : ‖q ^ 2‖ ≤ 1 := (norm_pow q 2).trans_le (pow_le_one₀ (norm_nonneg _) hq.2.2)
  have re : |(g q).re| * |(q ^ 2).im| ≤ |(q ^ 2 * g q).im| + |(g q).im| * |(q ^ 2).re| := by
    rw [← abs_mul, ← abs_mul, show (g q).re * (q ^ 2).im = (q ^ 2 * g q).im - (g q).im * (q ^ 2).re by
      rw [Complex.mul_im]; ring]
    exact abs_sub _ _
  linarith [mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (g q)) (abs_nonneg (q ^ 2).im),
    mul_le_of_le_one_right (abs_nonneg (g q).im) ((Complex.abs_im_le_norm _).trans sq),
    mul_le_of_le_one_right (abs_nonneg (g q).im) ((Complex.abs_re_le_norm _).trans sq)]

/-- The maximum principle. Taking powers of `g` removes the constant from the previous bound. -/
theorem norm_le (h : RealOrBounded g K) (hK : 0 ≤ K) : ∀ q ∈ quarter, ‖g q‖ ≤ K := by
  refine fun p hp => le_of_openQuarter hp h.continuousOn.norm continuousAt_const
    (.of_forall fun q hq => le_of_not_gt fun lt => ?_)
  have g0 := hK.trans_lt lt
  have pos : 0 < |(q ^ 2).im| := by
    rw [sq, Complex.mul_im]
    exact abs_pos.2 (add_pos (mul_pos hq.1.1 hq.2) (mul_pos hq.2 hq.1.1)).ne'
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos pos three_pos) ((div_lt_one g0).2 lt)
  rw [div_pow, div_lt_iff₀ (pow_pos g0 n)] at hn
  have := (h.pow n).norm_mul_le (pow_nonneg hK n) (openQuarter_subset_quarter hq)
  rw [norm_pow] at this
  linarith

end RealOrBounded

/-! ## Under the ceilings, hence under the sheet -/

/-- A function that is real on the real axis and has imaginary part `π / 2`, a quarter turn, on the cut. -/
theorem exists_turn {σ : ℝ} (hσ : σ ∈ Ioc 0 1) : ∃ u : ℂ → ℂ, ContinuousOn u quarter ∧ DifferentiableOn ℂ u halfDisc ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (u x).im = 0) ∧ ∀ q ∈ cut σ, (u q).im = π / 2 := by
  have regular := regular_log_radical_add (modulus_mem hσ)
  exact ⟨_, regular.continuousOn, regular.differentiableOn.mono halfDisc_subset,
    fun x hx => regular.im_eq_zero x (ofReal_mem_extendedHalfDisc (by linarith [(modulus_mem hσ).1]) hx),
    fun _ => log_radical_add_on_cut hσ⟩

/-- A real entire function that is under the two ceilings of rate `R` and degree `N`, up to the factor `K`. -/
structure UnderCeilings (R : ℝ) (N : ℕ) (K : ℝ) (f : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  map_conj : ∀ q, f (conj q) = conj (f q)
  circle : ∀ q, ‖q‖ = 1 → ‖f q‖ ≤ K * exp (N * (R * log 2))
  axis : ∀ q, q.re = 0 → ‖f q‖ ≤ K * ‖1 + q‖ ^ N

theorem UnderCeilings.nonneg {R : ℝ} {N : ℕ} (h : UnderCeilings R N K g) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.circle 1 norm_one)) (exp_pos _)

theorem conj_eq_neg {q : ℂ} (h : q.re = 0) : conj q = -q := Complex.ext (by simp [h]) (by simp)

theorem norm_one_sub_of_re_eq_zero {q : ℂ} (h : q.re = 0) : ‖1 - q‖ = ‖1 + q‖ := by
  rw [← Complex.norm_conj (1 + q), map_add, map_one, conj_eq_neg h, sub_eq_add_neg]

theorem norm_one_add_pos {q : ℂ} (h : 0 ≤ q.re) : 0 < ‖1 + q‖ :=
  lt_of_lt_of_le (by rw [Complex.add_re, Complex.one_re]; linarith) (Complex.re_le_norm _)

/-- Even and odd parts. -/
theorem UnderCeilings.part {R s : ℝ} {N : ℕ} (h : UnderCeilings R N K g) (hs : |s| = 1) :
    UnderCeilings R N (2 * K) fun q => g q + s * g (-q) := by
  have le (q : ℂ) : ‖g q + s * g (-q)‖ ≤ ‖g q‖ + ‖g (-q)‖ := by simpa [hs] using norm_add_le (g q) (s * g (-q))
  have := h.differentiable
  refine ⟨by fun_prop, fun q => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [map_add, map_mul, ← h.map_conj, ← h.map_conj, map_neg, Complex.conj_ofReal]
  · linarith [le q, h.circle q hq, h.circle (-q) (by rwa [norm_neg])]
  · have := h.axis (-q) (by simp [hq])
    rw [← sub_eq_add_neg, norm_one_sub_of_re_eq_zero hq] at this
    linarith [le q, h.axis q hq]

namespace DualSheet

variable {R α β : ℝ} (V : DualSheet R α β)

/-- `w` is `-N φ`, corrected by at most `B` so that `e^w` is real on the real axis and has phase `γ` on the cut. -/
structure Exponent (N : ℕ) (γ B : ℝ) (w : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn w quarter
  differentiableOn : DifferentiableOn ℂ w halfDisc
  im_real : ∀ x ∈ Icc (0 : ℝ) 1, (w x).im = 0
  im_cut : ∃ n : ℤ, ∀ q ∈ cut V.σ, (w q).im = γ + n * (2 * π)
  close : ∀ q ∈ quarter, |(w q).re + N * (V.φ q).re| ≤ B

/-- One bound on the correction serves for every degree and every phase: we add at most four quarter turns. -/
theorem exists_exponent : ∃ B, ∀ N γ, ∃ w, V.Exponent N γ B w := by
  obtain ⟨u, cont, hol, real, on_cut⟩ := exists_turn V.σ_mem
  obtain ⟨B, hB⟩ := isCompact_quarter.exists_bound_of_continuousOn cont
  refine ⟨4 * B, fun N γ => ?_⟩
  obtain ⟨τ, τ0, τ4, n, hτ⟩ :
      ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 4 ∧ ∃ n : ℤ, τ * (π / 2) - N * (V.φ Complex.I).im = γ + n * (2 * π) := by
    obtain ⟨y, hy⟩ : ∃ y, y * (2 * π) = γ + N * (V.φ Complex.I).im := ⟨_, div_mul_cancel₀ _ (by linarith [pi_pos])⟩
    exact ⟨4 * (y - ⌊y⌋), by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y], -⌊y⌋,
      by push_cast; linarith⟩
  refine ⟨fun z => τ * u z - (N : ℝ) * V.φ z, ?_, ?_, fun x hx => ?_, ⟨n, fun z hz => ?_⟩, fun z hz => ?_⟩
  · exact (cont.const_mul _).sub (V.continuousOn.const_mul _)
  · exact (hol.const_mul _).sub fun z hz => ((V.hasDerivAt z hz).differentiableAt.const_mul _).differentiableWithinAt
  · simp [real x hx, V.im_real x hx]
  · simpa [on_cut z hz, V.im_cut z hz] using hτ
  · simpa [abs_mul, abs_of_nonneg τ0] using
      mul_le_mul τ4 ((Complex.abs_re_le_norm _).trans (hB z hz)) (abs_nonneg _) (by norm_num)

variable {V} in
/-- If `f e^(i γ)` is real on the imaginary axis, then the maximum principle applies to `f e^w`. -/
theorem Exponent.realOrBounded {N : ℕ} {γ B : ℝ} {f w : ℂ → ℂ} (hw : V.Exponent N γ B w) (hf : UnderCeilings R N K f)
    (phase : ∀ q : ℂ, q.re = 0 → (f q).re * sin γ + (f q).im * cos γ = 0) :
    RealOrBounded (fun z => f z * Complex.exp (w z)) (K * exp B) := by
  have edge (z : ℂ) (hz : z ∈ quarter) (h : ‖f z‖ ≤ K * exp (N * (V.φ z).re)) :
      ‖f z * Complex.exp (w z)‖ ≤ K * exp B := by
    rw [norm_mul, Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [mul_assoc, ← exp_add, add_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (hw.close z hz)).2) hf.nonneg
  refine ⟨hf.differentiable.continuous.continuousOn.mul hw.continuousOn.cexp,
    hf.differentiable.differentiableOn.mul hw.differentiableOn.cexp, fun z hz out => ?_⟩
  -- Bounded on the circle.
  by_cases circle : ‖z‖ = 1
  · exact .inl (edge z hz (V.re_circle z hz circle ▸ hf.circle z circle))
  -- Real on the real axis.
  by_cases im : z.im = 0
  · have e : (z.re : ℂ) = z := Complex.ext rfl im.symm
    have f_im : (f z).im = 0 := Complex.conj_eq_iff_im.1 (by rw [← hf.map_conj, Complex.conj_eq_iff_im.2 im])
    have w_im : (w z).im = 0 := e ▸ hw.im_real z.re ⟨hz.1, (Complex.re_le_norm z).trans hz.2.2⟩
    exact .inr ⟨by simp [sq, im], by simp [Complex.exp_im, f_im, w_im]⟩
  have re : z.re = 0 := by_contra fun re => out ⟨⟨hz.1.lt_of_ne' re, hz.2.2.lt_of_ne circle⟩, hz.2.1.lt_of_ne' im⟩
  rcases le_total z.im V.σ with slit | above
  · -- Bounded on the slit.
    refine .inl (edge z hz ?_)
    rw [V.re_slit z hz re slit, exp_nat_mul, exp_log (norm_one_add_pos hz.1)]
    exact hf.axis z re
  · -- Real on the cut.
    obtain ⟨n, on_cut⟩ := hw.im_cut
    refine .inr ⟨by simp [sq, re], ?_⟩
    rw [Complex.mul_im, Complex.exp_im, Complex.exp_re, on_cut z ⟨re, above, (Complex.im_le_norm z).trans hz.2.2⟩,
      sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
    linear_combination exp (w z).re * phase z re

/-- The claim for a function that has a constant phase on the imaginary axis. -/
theorem norm_le_of_phase : ∃ C > 0, ∀ N K f (γ : ℝ), UnderCeilings R N K f →
    (∀ q : ℂ, q.re = 0 → (f q).re * sin γ + (f q).im * cos γ = 0) →
    ∀ q ∈ quarter, ‖f q‖ ≤ C * K * exp (N * (V.φ q).re) := by
  obtain ⟨B, exponent⟩ := V.exists_exponent
  refine ⟨exp B * exp B, by positivity, fun N K f γ hf phase q hq => ?_⟩
  obtain ⟨w, hw⟩ := exponent N γ
  have nonneg := mul_nonneg hf.nonneg (exp_pos B).le
  have maximum := (hw.realOrBounded hf phase).norm_le nonneg q hq
  rw [norm_mul, Complex.norm_exp, ← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg] at maximum
  calc ‖f q‖ ≤ K * exp B * exp (-(w q).re) := maximum
    _ ≤ K * exp B * exp (B + N * (V.φ q).re) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 (hw.close q hq)).1])) nonneg
    _ = _ := by rw [exp_add]; ring

/-- What is under both ceilings is under the sheet. -/
theorem under_sheet :
    ∃ C > 0, ∀ N K f, UnderCeilings R N K f → ∀ q ∈ quarter, ‖f q‖ ≤ C * K * exp (N * (V.φ q).re) := by
  obtain ⟨C, C0, hC⟩ := V.norm_le_of_phase
  refine ⟨2 * C, by positivity, fun N K f hf q hq => ?_⟩
  have even := hC N _ _ 0 (hf.part abs_one) (fun z hz => by simp [← conj_eq_neg hz, hf.map_conj]) q hq
  have odd := hC N _ _ (π / 2) (hf.part (s := -1) (by simp))
    (fun z hz => by simp [← conj_eq_neg hz, hf.map_conj]) q hq
  have sum := norm_add_le (f q + (1 : ℝ) * f (-q)) (f q + (-1 : ℝ) * f (-q))
  rw [show f q + (1 : ℝ) * f (-q) + (f q + (-1 : ℝ) * f (-q)) = 2 * f q by push_cast; ring,
    norm_mul, Complex.norm_two] at sum
  linarith

end DualSheet

end DelsarteLimit
