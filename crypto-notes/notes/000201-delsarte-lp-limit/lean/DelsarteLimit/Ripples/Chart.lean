import DelsarteLimit.Sheet.Radical
import DelsarteLimit.Sheet.Regular

/-! # A coordinate in which a given edge is the unit circle

The bump of `Bump.lean` lives on the unit circle, and we need it on either edge. For the inner edge the coordinate is
`q` itself. For the outer edge it is `k (1 - q²) / (M + 2 q)`, where `M = √(4 q² + k² (1 - q²)²)`. This opens the
slit. -/

noncomputable section

open Set Real ComplexConjugate

namespace DelsarteLimit

/-- `v` maps the half disc into itself, the edge `e` to the circle, and the other edge and the cut to the imaginary
axis. -/
structure Chart (σ ρ : ℝ) (e : Edge) (v : ℂ → ℂ) : Prop where
  admissible : Admissible σ ρ v
  mem : ∀ q ∈ quarter ∪ halfDisc, 0 ≤ (v q).re ∧ ‖v q‖ ≤ 1
  own : ∀ θ ∈ Icc 0 (e.maxFreq σ), ‖v (e.path θ)‖ = 1
  strictAntiOn : StrictAntiOn (fun θ => (v (e.path θ)).re) (Icc 0 (e.maxFreq σ))
  other : ∀ θ ∈ Icc 0 (e.other.maxFreq σ), (v (e.other.path θ)).re = 0
  corner : v e.corner = 1
  deriv : ∃ γ > 0, HasDerivAt v (e.dir * γ : ℝ) e.corner
  pos : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ e.other.corner → 0 < (v x).re

variable {σ ρ k θ : ℝ} {q : ℂ}

theorem chart_inner : Chart σ ρ .inner fun q => q where
  admissible := ⟨regular_id, fun _ h => h.1⟩
  mem _ h := h.elim (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1.le, h.2.le⟩
  own θ _ := Complex.norm_exp_ofReal_mul_I θ
  strictAntiOn a ha b hb h := by
    simp only [Edge.path, Complex.exp_ofReal_mul_I_re]
    exact cos_lt_cos_of_nonneg_of_le_pi ha.1 (hb.2.trans (half_le_self pi_pos.le)) h
  other θ _ := by rw [Edge.other, Edge.path, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  corner := Complex.ofReal_one
  deriv := ⟨1, one_pos, (hasDerivAt_id' _).congr_deriv (by simp [Edge.dir])⟩
  pos x hx ne := hx.1.lt_of_ne' ne

/-- The coordinate for the outer edge. -/
def openSlit (k : ℝ) (q : ℂ) : ℂ := k * (1 - q ^ 2) / (radical k q + 2 * q)

/-- The quarter disc is mapped into the closed half disc. -/
theorem openSlit_mem_of_quarter (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 0 ≤ (openSlit k q).re ∧ ‖openSlit k q‖ ≤ 1 := by
  have square : radical k q ^ 2 = 4 * q ^ 2 + (k * (1 - q ^ 2)) ^ 2 := by rw [radical_sq, mul_pow]
  have Mx := radical_re_nonneg k q
  have My := radical_im_nonneg hk hq
  obtain ⟨x, y, norm⟩ := hq
  have k₀ := hk.1
  have disc : 0 ≤ 1 - q.re ^ 2 - q.im ^ 2 := by
    linarith [Complex.sq_norm_sub_sq_re q, pow_le_one₀ (n := 2) (norm_nonneg q) norm]
  have nx : (k * (1 - q ^ 2)).re = k * (1 - q.re ^ 2 - q.im ^ 2 + 2 * q.im ^ 2) := by
    rw [Complex.re_ofReal_mul]; congr 1; simp [sq]; ring
  have ny : (k * (1 - q ^ 2)).im = -(2 * k * q.re * q.im) := by simp [sq]; ring
  rw [openSlit]
  generalize radical k q = M, k * (1 - q ^ 2) = n at *
  have re : M.re * M.re - M.im * M.im = 4 * (q.re * q.re - q.im * q.im) + (n.re * n.re - n.im * n.im) := by
    simpa [sq] using congrArg Complex.re square
  have im : M.re * M.im + M.im * M.re = 4 * (q.re * q.im + q.im * q.re) + (n.re * n.im + n.im * n.re) := by
    simpa [sq] using congrArg Complex.im square
  constructor
  · -- The numerator `n` makes at most a right angle with `q`, and therefore with `M = √(4 q² + n²)`.
    have n₀ : 0 ≤ n.re := by rw [nx]; positivity
    have n₁ : 0 ≤ -n.im := by rw [ny, neg_neg]; positivity
    have along_q : 0 ≤ n.re * q.re + n.im * q.im := by rw [nx, ny]; linarith [mul_nonneg (mul_nonneg k₀.le x) disc]
    have along_M : 0 ≤ n.re * M.re + n.im * M.im := by
      rcases My.eq_or_lt with zero | My
      · rw [← zero, mul_zero]; positivity
      rcases y.eq_or_lt with zero | y
      · rw [ny, ← zero, mul_zero, neg_zero, zero_mul]; positivity
      have n₀ : 0 < n.re := by rw [nx]; positivity
      have key : (n.re * M.im + -n.im * M.re) * (n.re * M.re + n.im * M.im) =
          4 * (n.re * q.im + -n.im * q.re) * (n.re * q.re + n.im * q.im) := by
        linear_combination (n.re ^ 2 - n.im ^ 2) / 2 * im - n.re * n.im * re
      generalize -n.im = m at key n₁
      exact le_of_mul_le_mul_left (by rw [key, mul_zero]; positivity) (show 0 < n.re * M.im + m * M.re by positivity)
    rw [Complex.div_re, ← add_div]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  · -- We have `n² = (M + 2 q) (M - 2 q)`, and the first factor is the larger.
    have less : ‖M - 2 * q‖ ≤ ‖M + 2 * q‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith [mul_nonneg Mx x, mul_nonneg My y])
    rw [norm_div]
    refine div_le_one_of_le₀ (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) (norm_nonneg _)
    rw [← norm_pow, show n ^ 2 = (M + 2 * q) * (M - 2 * q) by linear_combination -square, norm_mul, sq]
    gcongr

/-- So is the half disc, by symmetry. -/
theorem openSlit_mem (hk : k ∈ Ioc 0 1) (hq : q ∈ halfDisc) : 0 ≤ (openSlit k q).re ∧ ‖openSlit k q‖ ≤ 1 := by
  rcases le_total 0 q.im with upper | lower
  · exact openSlit_mem_of_quarter hk ⟨hq.1.le, upper, hq.2.le⟩
  have hq' : conj q ∈ halfDisc := ⟨hq.1, by simpa using hq.2⟩
  have pos {q} (hq : q ∈ halfDisc) := radical_re_pos hk (extendedHalfDisc_subset_domain hk (halfDisc_subset hq))
  have symmetric : radical k (conj q) = conj (radical k q) :=
    (sq_eq_sq_iff_eq_or_eq_neg.1
      (by rw [← map_pow, radical_sq, radical_sq]; simp [map_ofNat])).resolve_right fun h => by
      have := pos hq'
      rw [h, Complex.neg_re, Complex.conj_re] at this
      linarith [pos hq]
  have := openSlit_mem_of_quarter hk (q := conj q) ⟨hq'.1.le, by simpa using lower, hq'.2.le⟩
  rwa [show openSlit k (conj q) = conj (openSlit k q) by simp [openSlit, symmetric, map_ofNat],
    Complex.conj_re, Complex.norm_conj] at this

theorem sin_le_modulus (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (Edge.outer.maxFreq σ)) : sin θ ∈ Icc 0 (modulus σ) := by
  have le := hθ.2.trans Edge.outer.maxFreq_le
  exact ⟨sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos]),
    (le_arcsin_iff_sin_le' ⟨by linarith [pi_pos, hθ.1], le⟩).1 hθ.2⟩

/-- The slit is mapped to the unit circle. -/
theorem openSlit_path (hσ : σ ∈ Ioc 0 1) (hθ : θ ∈ Icc 0 (Edge.outer.maxFreq σ)) :
    ‖openSlit (modulus σ) (Edge.outer.path θ)‖ = 1 ∧
    (openSlit (modulus σ) (Edge.outer.path θ)).im = -(sin θ / modulus σ) := by
  have mem : θ ∈ Icc 0 (π / 2) := ⟨hθ.1, hθ.2.trans Edge.outer.maxFreq_le⟩
  have le := (sin_le_modulus hσ hθ).2
  have s₀ := (Edge.tan_half_mem mem).1
  have k₀ := (modulus_mem hσ).1
  rw [sin_eq_two_mul_tan_half_div_one_add_tan_half_sq] at le ⊢
  rw [Edge.path]
  generalize tan (θ / 2) = s, modulus σ = k at *
  rw [div_le_iff₀ (by positivity)] at le
  have square := sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (by positivity) le 2))
  rw [openSlit, radical_slit s₀ le, show k * (1 - (s * Complex.I) ^ 2) = (k * (1 + s ^ 2) : ℝ) by
    rw [mul_pow, Complex.I_sq]; push_cast; ring, div_div, mul_comm _ k]
  have pos : 0 < k * (1 + s ^ 2) := by positivity
  generalize k * (1 + s ^ 2) = n at *
  generalize √(n ^ 2 - (2 * s) ^ 2) = M at *
  have normSq : Complex.normSq (M + 2 * (s * Complex.I)) = n ^ 2 := by simp [Complex.normSq_apply]; linarith
  constructor
  · rw [norm_div, Complex.norm_of_nonneg pos.le, Complex.norm_def, normSq, sqrt_sq pos.le, div_self pos.ne']
  · rw [Complex.div_im, normSq]; simp; field_simp

theorem chart_outer (hσ : σ ∈ Ioc 0 1) : Chart σ (modulus σ / 4) .outer (openSlit (modulus σ)) := by
  have hk := modulus_mem hσ
  have k₀ := hk.1
  have ne : (modulus σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k₀.ne'
  have deriv {q} (hq : q ∈ domain (modulus σ)) :=
    (((hasDerivAt_pow 2 q).const_sub 1).const_mul (modulus σ : ℂ)).fun_div
      ((hasDerivAt_radical hk hq).fun_add ((hasDerivAt_id' q).const_mul 2))
      (Complex.ne_zero_of_re_pos (radical_add_re_pos hk hq))
  have real (x : ℝ) : openSlit (modulus σ) x =
      (modulus σ * (1 - x ^ 2) / (√(4 * x ^ 2 + modulus σ ^ 2 * (1 - x ^ 2) ^ 2) + 2 * x) : ℝ) := by
    rw [openSlit, radical_ofReal]; push_cast; rfl
  refine
    { admissible :=
        { continuousOn := ?_
          differentiableOn q hq :=
            (deriv (extendedHalfDisc_subset_domain hk hq)).differentiableAt.differentiableWithinAt
          im_eq_zero x _ := by rw [real, Complex.ofReal_im]
          re_cut q hq := ?_ }
      mem q hq := hq.elim (openSlit_mem_of_quarter hk) (openSlit_mem hk)
      own θ hθ := (openSlit_path hσ hθ).1
      strictAntiOn a ha b hb h := ?_
      other θ hθ := ?_
      corner := by simp [openSlit, Edge.corner, radical_zero hk, ne]
      deriv := ⟨2 / modulus σ, by positivity, ?_⟩
      pos x hx ne := ?_ }
  · -- The map is continuous.
    exact (Continuous.continuousOn (by fun_prop)).div
      ((continuousOn_radical hk).add (continuousOn_const.mul continuousOn_id))
      fun q hq => Complex.slitPlane_ne_zero (radical_add_mem_slitPlane hk hq)
  · -- It is imaginary on the cut.
    rw [eq_mul_I hq.1, openSlit, radical_cut k₀.le (modulus_mul_le hσ hq.2)]
    simp [Complex.div_re, sq]
  · -- Its real part falls along the slit.
    have lt : sin a < sin b :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, ha.1]) (hb.2.trans Edge.outer.maxFreq_le) h
    have := (sin_le_modulus hσ ha).1
    refine lt_of_pow_lt_pow_left₀ 2 (openSlit_mem_of_quarter hk (Edge.path_mem_quarter _ ha)).1 ?_
    simp only [← Complex.sq_norm_sub_sq_im, openSlit_path hσ ha, openSlit_path hσ hb, neg_sq, sub_lt_sub_iff_left]
    gcongr
  · -- It is imaginary on the inner edge.
    have hq := Edge.path_mem_quarter _ hθ
    have norm : ‖Edge.outer.other.path θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    generalize Edge.outer.other.path θ = q at *
    have circle := Complex.sq_norm_sub_sq_re q
    rw [norm] at circle
    rw [openSlit, radical_circle hk hq norm, Complex.div_re, ← add_div]
    refine div_eq_zero_iff.2 (.inl ?_)
    generalize √(1 - modulus σ ^ 2 * q.im ^ 2) = d
    simp [sq]
    linear_combination 2 * modulus σ * q.re * (1 + d) * circle
  · -- Its derivative at the corner is `-2 / k`.
    refine (deriv (ofReal_mem_domain hk le_rfl)).congr_deriv ?_
    simp [radical_zero hk, Edge.dir]
    field_simp
  · -- It is positive on the real axis.
    have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2.lt_of_ne ne]
    have := hx.1
    rw [real, Complex.ofReal_re]
    positivity

theorem exists_chart (hσ : σ ∈ Ioc 0 1) : ∀ e, ∃ ρ > 0, ∃ v, Chart σ ρ e v
  | .inner => ⟨1, one_pos, _, chart_inner⟩
  | .outer => ⟨_, div_pos (modulus_mem hσ).1 four_pos, _, chart_outer hσ⟩

end DelsarteLimit
