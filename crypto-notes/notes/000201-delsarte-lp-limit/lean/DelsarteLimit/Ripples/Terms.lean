import DelsarteLimit.Excess.NoExcess
import DelsarteLimit.Ripples.Multiplier

/-! # What each term contributes once the test function is multiplied (Proposition 11.1)

The yardstick is the zeroth term of the other side, whose saddle is the corner of the edge `e`. Against it, every term
outside the bulk of the side `e` is exponentially small or is positive. -/

open Set Real Filter Topology

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge) {θ₁ θ₂ ρ r : ℝ}

variable {U} in
/-- A bound in terms of the level becomes, with the coefficient, a bound in terms of the excess. -/
theorem Identity.abs_coeff_mul_le {N j : ℕ} (I : U.Identity N) {y L m : ℝ}
    (h : |y| ≤ L * exp (N * (U.level e (e.order N j) + m))) :
    |I.coeff e j * y| ≤ L * exp (N * m) * I.excess e j := by
  rw [abs_mul, abs_of_nonneg (I.nonneg e j), Identity.excess]
  exact (mul_le_mul_of_nonneg_left h (I.nonneg e j)).trans_eq (by rw [mul_add, exp_add]; ring)

variable {U} in
/-- Near the real axis, the right half of a heavy term is lower than its left half by a fixed amount. -/
theorem NearlyReal.height_heavy_le {a : ℝ} {q : ℂ} {N j : ℕ} (h : U.NearlyReal a q) (ha : 0 < a) (hN : 0 < N)
    (heavy : N < 2 * j) (light : e.order N j ≤ U.dist e) :
    U.height e (j / N) q ≤ U.height e (e.order N j) q - a * (1 - 2 * U.dist e) := by
  have half := (U.dist_mem e).2
  rcases e.order_cases hN j with ⟨_, -⟩ | ⟨-, -, ⟨rfl, eq⟩ | ⟨-, eq⟩⟩
  · omega
  · have ratio := log_le_log (h.pos _) h.ratio
    rw [log_mul (exp_pos _).ne' ((h.pos _).trans_le (h.le _)).ne', log_exp] at ratio
    rw [show (j / N : ℝ) = 1 - Edge.outer.order N j by linarith]
    unfold height
    linarith [mul_le_mul_of_nonneg_left ratio (show 0 ≤ 1 - 2 * Edge.outer.order N j by linarith),
      mul_le_mul_of_nonneg_left light ha.le]
  · linarith

/-- A light term is small if its saddle lies near the other edge. So is a heavy term, whose saddle lies in the left half
of the ring. -/
theorem small_of_saddle (e' : Edge) (hr : 0 < r) (hρ : ρ ∈ Ioc 0 U.ρ) :
    ∃ θ > 0, ∃ L > 0, ∀ c ψ, U.Multiplier e θ₁ θ₂ ρ r c ψ → (∀ q ∈ quarter, ‖ψ q‖ ≤ θ) →
      ∀ N > 0, ∀ (I : U.Identity N), ∀ j ≤ N, e'.order N j ≤ U.dist e' →
        |U.saddle e' (e'.order N j) - e.other.corner| ≤ r ∨ N < 2 * j →
        |I.contribution 1 ψ e' j| ≤ L * exp (N * ((ψ e.corner).re - c)) * I.excess e' j := by
  obtain ⟨a, margin⟩ := U.exists_margin
  have ha := margin.pos
  obtain ⟨d, hd, L, hL, contour⟩ := U.flux_le_of_light e' (lt_min hr ha)
  have gap : 0 < 1 - 2 * U.dist e' := by linarith [(U.dist_mem e').2]
  obtain ⟨θ, hθ, θd, θa⟩ : ∃ θ, 0 < θ ∧ θ ≤ d / 2 ∧ θ ≤ a * (1 - 2 * U.dist e') / 2 :=
    ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨θ, hθ, L * a⁻¹, by positivity, fun c ψ hψ small N hN I j hj light which => I.abs_coeff_mul_le e' ?_⟩
  have mem : e'.order N j ∈ Icc 0 (U.dist e') := ⟨(e'.order_mem hN hj).1, light⟩
  -- The multiplier makes the left half small all along the contour, so only the right half needs an argument.
  have enough {q} (hq : q ∈ quarter) (low : U.height e' (e'.order N j) q ≤ U.level e' (e'.order N j))
      (right : (ψ q).re + U.height e' (j / N) q ≤ U.level e' (e'.order N j) + ((ψ e.corner).re - c)) :=
    (margin.tame q hq).norm_term_le e' ha abs_one hN hj right (by linarith [hψ.left_half q hq])
  have order {q} (hq : q ∈ quarter) := (margin.tame q hq).height_le_order (j := j) e' hN
  have spread {q} (hq : q ∈ quarter) : (ψ q).re ≤ (ψ e.corner).re - c + 2 * θ := by
    linarith [hψ.left_half q hq, (Complex.re_le_norm _).trans (small q hq)]
  rw [mul_assoc]
  refine contour _ mem ρ hρ.1 _ _ (U.admissible_term e' abs_one hρ.2 hψ.admissible hj)
    (fun q hq low near => enough hq low ?_) fun q hq low => enough hq (by linarith) ?_
  · -- Near the saddle, either the multiplier is small or the right half is.
    obtain ⟨near_r, near_a⟩ := lt_min_iff.1 near
    rcases which with close | heavy
    · have triangle := norm_add_le (q - U.saddle e' (e'.order N j)) (U.saddle e' (e'.order N j) - e.other.corner : ℝ)
      rw [Complex.norm_real, norm_eq_abs, Complex.ofReal_sub, sub_add_sub_cancel] at triangle
      linarith [hψ.other_corner q hq (by linarith), order hq]
    · have real := margin.nearlyReal _ (U.saddle_mem _ mem) q (by rwa [Metric.mem_ball, dist_eq_norm])
      linarith [real.height_heavy_le e' ha hN heavy light, spread hq]
  · -- Away from the saddle, the term has fallen by more than the multiplier can make up.
    linarith [spread hq, order hq]

/-- The bulk terms of the other side are small, because the multiplier is small on their edge. -/
theorem small_of_bulk (hρ : ρ ∈ Ioc 0 U.ρ) :
    ∃ L > 0, ∀ c ψ, U.Multiplier e θ₁ θ₂ ρ r c ψ →
      ∀ N > 0, ∀ (I : U.Identity N), ∀ j ≤ N, U.dist e.other ≤ e.other.order N j →
        |I.contribution 1 ψ e.other j| ≤ L * exp (N * ((ψ e.corner).re - c)) * I.excess e.other j := by
  obtain ⟨a, margin⟩ := U.exists_margin
  obtain ⟨L, hL, contour⟩ := U.flux_le_of_edge e.other
  refine ⟨L * a⁻¹, mul_pos hL (inv_pos.2 margin.pos), fun c ψ hψ N hN I j hj bulk => I.abs_coeff_mul_le _ ?_⟩
  rw [mul_assoc]
  refine contour ρ hρ.1 _ _ (U.admissible_term _ abs_one hρ.2 hψ.admissible hj) fun θ hθ => ?_
  have hq := e.other.path_mem_quarter hθ
  refine (margin.tame _ hq).norm_term_le_of_abs _ margin.pos abs_one hN hj ?_
  linarith [U.height_path_le_level _ ⟨bulk, (e.other.order_mem hN hj).2⟩ hθ,
    abs_le'.2 ⟨hψ.other_edge θ hθ, hψ.left_half _ hq⟩]

/-- The remaining light terms of the other side are positive, by Lemma 10.3. The multiplier moves the saddle, at a cost
in proportion to the square of its derivative. -/
theorem Margin.positive_of_saddle {U : Sheet} {a : ℝ} (margin : U.Margin a) (hr : 0 < r) (hρ : ρ ∈ Ioc 0 a) :
    ∃ θ > 0, ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ c ψ, U.Multiplier e θ₁ θ₂ ρ r c ψ →
      (∀ q ∈ quarter ∪ extendedHalfDisc ρ, ‖ψ q‖ ≤ θ) →
      ∀ j, 2 * j ≤ N → j / N ≤ U.dist e.other → r ≤ |U.saddle e.other (j / N) - e.other.corner| →
      exp (N * (U.level e.other (j / N) + (ψ (U.saddle e.other (j / N))).re -
        C * ‖deriv ψ (U.saddle e.other (j / N))‖ ^ 2)) / N ^ 2 ≤ flux U.σ (U.term N 1 ψ e.other j) := by
  have ha := margin.pos
  obtain ⟨b, hb, below⟩ := U.saddleWeight_le e.other
  obtain ⟨θ, hθ, C, hC, saddle⟩ := U.le_flux e.other (sub_lt_self _ (show 0 < b * r ^ 2 by positivity)) hρ.1 ha
  refine ⟨θ, hθ, C, hC, ?_⟩
  filter_upwards [saddle, eventually_gt_atTop 0] with N saddle hN c ψ hψ small j hj light far
  have mem : (j / N : ℝ) ∈ Icc 0 (U.dist e.other) := ⟨by positivity, light⟩
  have τ := U.saddle_mem _ mem
  have le : j ≤ N := by omega
  refine saddle j ?_ ψ
    (fun q => U.term N 1 ψ e.other j q / (Complex.exp (N * ψ q) * U.monomial e.other N j q)) _ hψ.admissible.1
    (fun q hq => small q (.inr hq)) (U.admissible_term _ abs_one (hρ.2.trans margin.le_ρ) hψ.admissible le)
    (fun q hq => ?_) fun q hq => ?_
  · -- The saddle is away from the corner, so the weight is away from the bulk.
    have := below _ τ
    rw [U.saddleWeight_saddle _ mem, ← sq_abs] at this
    exact (div_le_iff₀ (by exact_mod_cast hN)).1 (this.trans (by gcongr))
  · -- The folded term is nowhere much larger than its monomial.
    rw [(margin.tame q hq).norm_monomial _ hN le, mul_assoc, ← exp_add, mul_comm θ, ← mul_add]
    refine (margin.tame q hq).norm_term_le_of_abs _ ha abs_one hN le ?_
    rw [Edge.order_of_le _ hj]
    linarith [Complex.abs_re_le_norm (ψ q), small q (.inl hq)]
  · -- Near the saddle its amplitude is positive.
    have near := margin.nearlyReal _ τ q (Metric.ball_subset_ball hρ.2 hq)
    have ne : U.monomial e.other N j q ≠ 0 := norm_pos_iff.1 (near.norm_monomial _ hN le ▸ exp_pos _)
    obtain ⟨amp, eq, h⟩ := near.along_light e.other ha abs_one hN hj (hψ.re_nonneg _ τ far q hq)
    rw [eq, mul_div_cancel_right₀ _ (mul_ne_zero (Complex.exp_ne_zero _) ne)]
    exact ⟨(mul_assoc _ _ _).symm, h⟩

end DelsarteLimit.Sheet
