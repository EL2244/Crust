import DelsarteLimit.Erasing.NearEdges
import DelsarteLimit.Erasing.Forms
import DelsarteLimit.Erasing.Duality

/-! # No polynomial is concentrated on the low weights (Proposition 9.1, Steps 1 to 3)

A polynomial of mass `1` is under both ceilings, and therefore under the sheet. The sheet falls away just inside each
edge, so Cauchy's estimate on a circle there makes all the low coefficients exponentially small, in either basis. -/

open Finset Filter Real ComplexConjugate Code

namespace DelsarteLimit

variable {N : ℕ} {R K α β : ℝ}

/-- The values of a real function on the right half of the disc are those on the quarter disc. -/
theorem exists_mem_quarter {f : ℂ → ℂ} (hf : ∀ q, f (conj q) = conj (f q)) {q : ℂ} (re : 0 ≤ q.re) (norm : ‖q‖ ≤ 1) :
    ∃ p ∈ quarter, ‖p‖ = ‖q‖ ∧ ‖1 + p‖ = ‖1 + q‖ ∧ ‖1 - p‖ = ‖1 - q‖ ∧ ‖f p‖ = ‖f q‖ := by
  rcases le_total 0 q.im with im | im
  · exact ⟨q, ⟨re, im, norm⟩, rfl, rfl, rfl, rfl⟩
  · refine ⟨conj q, ⟨re, neg_nonneg.2 im, (Complex.norm_conj q).trans_le norm⟩, Complex.norm_conj q, ?_, ?_, ?_⟩
    · rw [← Complex.norm_conj (1 + q), map_add, map_one]
    · rw [← Complex.norm_conj (1 - q), map_sub, map_one]
    · rw [hf, Complex.norm_conj]

/-- One polynomial written in the two bases, with total mass `K`. -/
structure TwoExpansions (R K : ℝ) (c d : Fin (N + 1) → ℝ) : Prop where
  eq : ∀ x y, binaryForm c x y = binaryForm d (x + y) (x - y)
  mass : K = (∑ j, |c j|) / exp (N * (R * log 2)) + ∑ w, |d w|

namespace TwoExpansions

variable {c d : Fin (N + 1) → ℝ}

theorem nonneg (h : TwoExpansions R K c d) : 0 ≤ K := by rw [h.mass]; positivity

/-- The polynomial is under both ceilings, and so are its reflections. -/
theorem underCeilings (h : TwoExpansions R K c d) {u v : ℂ → ℂ} (hu : Differentiable ℂ u)
    (hv : Differentiable ℂ v) (real : ∀ q, u (conj q) = conj (u q) ∧ v (conj q) = conj (v q))
    (circle : ∀ q, ‖q‖ = 1 → ‖u q‖ = 1 ∧ ‖v q‖ = 1)
    (axis : ∀ q, ‖1 - q‖ = ‖1 + q‖ → ‖u q + v q‖ = ‖1 + q‖ ∧ ‖u q - v q‖ = ‖1 + q‖) :
    UnderCeilings R N K fun q => binaryForm c (u q) (v q) := by
  refine ⟨by unfold binaryForm; fun_prop, fun q => by rw [(real q).1, (real q).2, binaryForm_conj],
    fun q hq => (norm_binaryForm_le c (circle q hq).1 (circle q hq).2).trans ?_, fun q hq => ?_⟩
  · rw [one_pow, mul_one, ← div_le_iff₀ (exp_pos _), h.mass]
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨add, sub⟩ := axis q (norm_one_sub_of_re_eq_zero hq)
    rw [h.eq, h.mass]
    exact (norm_binaryForm_le d add sub).trans (by gcongr; exact le_add_of_nonneg_left (by positivity))

end TwoExpansions

namespace DualSheet

variable {y : ℝ}

/-- The ordinary coefficients of degree below `α N` are exponentially small. -/
theorem low_inner (V : DualSheet R α β) (hy : y < α) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, ∀ (K : ℝ) (c d : Fin (N + 1) → ℝ), TwoExpansions R K c d →
      ∑ j : Fin (N + 1) with Fin.val j < y * N, |c j| ≤ exp (-κ * N) * (K * exp (N * (R * log 2))) := by
  obtain ⟨x, hy, hx⟩ := _root_.exists_between hy
  obtain ⟨r, hr, near⟩ := V.near_inner hx
  obtain ⟨C, C0, under⟩ := V.under_sheet
  obtain ⟨κ, hκ, low⟩ := low_coefficients_le hr hy C0
  refine ⟨κ, hκ, low.mono fun N low K c d h => ?_⟩
  -- Bound the polynomial on the right half of the circle `|q| = r`. For the left half, replace `q` by `-q`.
  refine low c _ (mul_nonneg h.nonneg (exp_pos _).le) fun q hq => ?_
  have half {f : ℂ → ℂ} (hf : UnderCeilings R N K f) {q : ℂ} (re : 0 ≤ q.re) (hq : ‖q‖ = r) :
      ‖f q‖ ≤ C * (K * exp (N * (R * log 2))) * exp (N * (x * log r)) := by
    obtain ⟨p, hp, norm, -, -, value⟩ := exists_mem_quarter hf.map_conj re (hq.trans_le hr.2.le)
    rw [← value, ← mul_assoc C, mul_assoc (C * K), ← exp_add, ← mul_add]
    exact (under N K f hf p hp).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (near p hp (norm.trans hq)) N.cast_nonneg)) (mul_nonneg C0.le h.nonneg))
  rcases le_total 0 q.re with re | re
  · exact half (h.underCeilings (differentiable_const 1) differentiable_fun_id (by simp) (by simp) (by simp)) re hq
  · simpa only [neg_neg] using half (h.underCeilings (differentiable_const 1) differentiable_neg (by simp) (by simp)
      (by simp [← sub_eq_add_neg])) (q := -q) (neg_nonneg.2 re) ((norm_neg q).trans hq)

/-- In the other basis, the coefficients of weight below `β N` are exponentially small. -/
theorem low_outer (V : DualSheet R α β) (hy : y < β) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, ∀ (K : ℝ) (c d : Fin (N + 1) → ℝ), TwoExpansions R K c d →
      ∑ w : Fin (N + 1) with Fin.val w < y * N, |d w| ≤ exp (-κ * N) * K := by
  obtain ⟨x, hy, hx⟩ := _root_.exists_between hy
  obtain ⟨r, hr, near⟩ := V.near_outer hx
  obtain ⟨C, C0, under⟩ := V.under_sheet
  obtain ⟨κ, hκ, low⟩ := low_coefficients_le hr hy C0
  refine ⟨κ, hκ, low.mono fun N low K c d h => ?_⟩
  -- The right half of the circle `|z| = r` lies in the half disc, where `z = (1 - q) / (1 + q)`.
  -- For the left half, replace `q` by `1 / q`, which reverses the polynomial.
  have half (z : ℂ) (re : 0 ≤ z.re) (hz : ‖z‖ = r) :
      ‖binaryForm d 1 z‖ ≤ C * K * exp (N * (x * log r)) ∧ ‖binaryForm d 1 (-z)‖ ≤ C * K * exp (N * (x * log r)) := by
    obtain ⟨q, q_re, q_norm, eq⟩ : ∃ q : ℂ, 0 ≤ q.re ∧ ‖q‖ ≤ 1 ∧ (1 + q) * z = 1 - q := by
      have pos := norm_one_add_pos re
      have small : z.re * z.re + z.im * z.im ≤ 1 :=
        (Complex.sq_norm z).ge.trans (pow_le_one₀ (norm_nonneg z) (hz.trans_le hr.2.le))
      refine ⟨(1 - z) / (1 + z), ?_, ?_, by linear_combination div_mul_cancel₀ (1 - z) (norm_pos_iff.1 pos)⟩
      · rw [Complex.div_re, ← add_div]
        refine div_nonneg ?_ (Complex.normSq_nonneg _)
        simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
        linarith
      · rw [norm_div, div_le_one pos]
        refine le_of_pow_le_pow_left₀ two_ne_zero pos.le ?_
        simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add, one_mul, Complex.conj_re]
        linarith
    have pos := norm_one_add_pos q_re
    have bound {f : ℂ → ℂ} (hf : UnderCeilings R N K f) {v : ℂ} (hv : f q = (1 + q) ^ N * v) :
        ‖v‖ ≤ C * K * exp (N * (x * log r)) := by
      obtain ⟨p, hp, -, add, sub, value⟩ := exists_mem_quarter hf.map_conj q_re q_norm
      have le := (under N K f hf p hp).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (near p hp (by rw [add, sub, ← eq, norm_mul, hz, mul_comm])) N.cast_nonneg)) (mul_nonneg C0.le h.nonneg))
      rw [value, hv, norm_mul, norm_pow, add, mul_add, exp_add, exp_nat_mul, exp_log pos, mul_left_comm (C * K)] at le
      exact le_of_mul_le_mul_left le (pow_pos pos N)
    constructor
    · exact bound (h.underCeilings (differentiable_const 1) differentiable_fun_id (by simp) (by simp) (by simp))
        (by rw [h.eq, ← binaryForm_mul, mul_one, eq])
    · exact bound (h.underCeilings differentiable_fun_id (differentiable_const 1) (by simp) (by simp)
          fun q e => ⟨by rw [add_comm], by rw [norm_sub_rev, e]⟩)
        (by rw [h.eq, ← binaryForm_mul, mul_one, mul_neg, eq, neg_sub, add_comm])
  refine low d K h.nonneg fun z hz => ?_
  rcases le_total 0 z.re with re | re
  · exact (half z re hz).1
  · simpa only [neg_neg] using (half (-z) (neg_nonneg.2 re) ((norm_neg z).trans hz)).2

/-- At rate `R`, no polynomial is concentrated below `β N`. -/
theorem unconcentrated_outer (V : DualSheet R α β) (hy : y < β) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, Unconcentrated N ((2 : ℝ) ^ (R * N)) (y * N) (exp (-κ * N)) := by
  obtain ⟨κ, hκ, low⟩ := V.low_outer hy
  refine ⟨κ, hκ, low.mono fun N low d => low _ _ d ⟨binaryForm_krawtchouk d, ?_⟩⟩
  rw [rpow_def_of_pos two_pos, show log 2 * (R * N) = N * (R * log 2) by ring]

/-- With the two bases exchanged: at rate `1 - R`, no polynomial is concentrated below `α N`. -/
theorem unconcentrated_inner (V : DualSheet R α β) (hy : y < α) :
    ∃ κ > 0, ∀ᶠ N : ℕ in atTop, Unconcentrated N ((2 : ℝ) ^ ((1 - R) * N)) (y * N) (exp (-κ * N)) := by
  obtain ⟨κ, hκ, low⟩ := V.low_inner hy
  refine ⟨κ, hκ, low.mono fun N low c => ?_⟩
  have pos : (0 : ℝ) < 2 ^ N := by positivity
  refine (low _ c (fun w => (∑ j, c j * krawtchouk N w j) / 2 ^ N) ⟨fun u v => ?_, rfl⟩).trans_eq (congrArg _ ?_)
  · have e := binaryForm_krawtchouk c (u + v) (u - v)
    rw [show u + v + (u - v) = 2 * u by ring, show u + v - (u - v) = 2 * v by ring, binaryForm_mul, mul_comm,
      ← div_eq_iff (pow_ne_zero N two_ne_zero)] at e
    rw [← e, binaryForm, binaryForm, sum_div]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_div_right_comm]
  · rw [rpow_def_of_pos two_pos, show log 2 * ((1 - R) * N) = N * log 2 - N * (R * log 2) by ring, exp_sub,
      exp_nat_mul (log 2), exp_log two_pos]
    simp only [abs_div, abs_of_pos pos, ← sum_div]
    rw [add_mul, div_mul_cancel₀ _ (exp_pos _).ne', div_div_eq_mul_div, mul_div_right_comm, add_comm]

end DualSheet

end DelsarteLimit
