import DelsarteLimit.Contours.Exponent
import DelsarteLimit.Excess.Uniformity

/-! # Going round the corner (Proposition 11.1)

At the corner of an edge, the zeroth term of the other side is no larger than the first bulk terms. We separate them by
moving the bulk's contour a distance of order `φ` outside the ring. There the bulk terms grow by only `o(φ²)`, while a
multiplier with a critical point at the same distance falls by a multiple of `φ²`. -/

noncomputable section

open Set Real Filter Topology

namespace DelsarteLimit

/-- The point `q` approaches the corner of the edge as `corner + z φ + o(φ)`. -/
structure Approach {ι : Type} (e : Edge) (l : Filter ι) (φ : ι → ℝ) (q : ι → ℂ) (z : ℂ) : Prop where
  scale : Tendsto φ l (𝓝[>] 0)
  velocity : Tendsto (fun i => (q i - e.corner) / φ i) l (𝓝 z)

namespace Approach

variable {ι : Type} {e : Edge} {l : Filter ι} {φ : ι → ℝ} {q : ι → ℂ} {z f' : ℂ} {f : ℂ → ℂ} (h : Approach e l φ q z)
include h

theorem pos : ∀ᶠ i in l, 0 < φ i := h.scale self_mem_nhdsWithin

theorem tendsto : Tendsto q l (𝓝 e.corner) := by
  have := (h.velocity.mul (h.scale.mono_right nhdsWithin_le_nhds).ofReal).add_const (e.corner : ℂ)
  rw [Complex.ofReal_zero, mul_zero, zero_add] at this
  exact this.congr' (h.pos.mono fun i pos => by simp [pos.ne'])

/-- The chain rule along such an approach. -/
theorem slope (hf : HasDerivAt f f' e.corner) :
    Tendsto (fun i => (f (q i) - f e.corner) / φ i) l (𝓝 (f' * z)) := by
  obtain ⟨g, lim, eq⟩ := hasDerivAt_iff_exists_slope.1 hf
  exact ((lim.comp h.tendsto).mul h.velocity).congr fun i => by rw [eq (q i), Function.comp_apply]; ring

end Approach

/-- Each edge leaves its corner vertically. -/
theorem Edge.exists_speed (e : Edge) : ∃ κ > (0 : ℝ), Approach e (𝓝[>] 0) id e.path (κ * Complex.I) := by
  obtain ⟨κ, hκ, h⟩ : ∃ κ > (0 : ℝ), HasDerivAt e.path (κ * Complex.I) 0 := by
    cases e
    · exact ⟨1, one_pos, ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.congr_deriv (by simp)⟩
    · have half := (hasDerivAt_tan (x := 0 / 2) (by simp)).comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const 2)
      exact ⟨1 / 2, one_half_pos, (half.ofReal_comp.mul_const Complex.I).congr_deriv (by simp)⟩
  exact ⟨κ, hκ, tendsto_id, by simpa [div_eq_inv_mul] using h.tendsto_slope_zero_right⟩

namespace Sheet

variable (U : Sheet) (e : Edge)

/-- A bound on how far any bulk monomial rises above its level. -/
def overshoot (q : ℂ) : ℝ := U.height e (U.dist e) q - U.height e (U.dist e) e.corner +
  max 0 (U.height e 1 q - U.height e 1 e.corner - (U.height e 0 q - U.height e 0 e.corner)) ^ 2 / 8

/-- At the corner, the monomial of weight `x` is below its level by at least `2 (x - dist)²`. That absorbs most of what
it can gain over the first bulk monomial. -/
theorem le_overshoot {x : ℝ} (hx : x ∈ Icc (U.dist e) (1 / 2)) (q : ℂ) :
    U.height e x q - U.level e x ≤ U.overshoot e q := by
  obtain ⟨d₀, d₁⟩ := U.dist_mem e
  have corner : U.height e x e.corner ≤ U.level e x - 2 * (x - U.dist e) ^ 2 := by
    rw [height, norm_P₀_corner, norm_P₁_corner, U.level_bulk e hx.1]
    exact pinsker ⟨d₀.le.trans hx.1, by linarith [hx.2]⟩ ⟨d₀, by linarith⟩
  have le := mul_le_mul_of_nonneg_left
    (le_max_right 0 (U.height e 1 q - U.height e 1 e.corner - (U.height e 0 q - U.height e 0 e.corner)))
      (sub_nonneg.2 hx.1)
  rw [overshoot]
  generalize max 0 (U.height e 1 q - U.height e 1 e.corner - (U.height e 0 q - U.height e 0 e.corner)) = m at le
  unfold height at *
  linarith [sq_nonneg (m - 4 * (x - U.dist e))]

/-- Outside the ring the overshoot is `o(φ²)`, because the saddle of the first bulk term is degenerate. -/
theorem tendsto_overshoot {ι : Type} {l : Filter ι} {φ : ι → ℝ} {q : ι → ℂ} {z : ℂ} (h : Approach e l φ q z)
    (outside : 0 ≤ e.dir * z.re) : Tendsto (fun i => U.overshoot e (q i) / φ i ^ 2) l (𝓝 0) := by
  obtain ⟨r, hr, M, -, jets⟩ := U.exists_jet e
  have jet := (jets _ e.corner_mem).1
  -- To first order `|P₁ / P₀|` does not grow outwards, so the heavier monomials gain nothing.
  have first (x : ℝ) (hx : x ∈ Icc 0 1) : Tendsto (fun i => (U.height e x (q i) - U.height e x e.corner) / φ i) l
      (𝓝 ((x - U.dist e) * U.slope e e.corner * z.re)) := by
    simpa only [Function.comp_def, Complex.div_ofReal_re, Complex.sub_re, re_exponent_zero, zero_add,
      U.exponent_one e x e.corner_mem, Complex.re_ofReal_mul, U.saddleWeight_corner] using
      (Complex.continuous_re.tendsto _).comp (h.slope ((jet x hx).hasDerivAt 0 _ (Metric.mem_closedBall_self hr.le)))
  have ratio := (((tendsto_const_nhds (x := 0)).max
    ((first 1 ⟨zero_le_one, le_rfl⟩).sub (first 0 ⟨le_rfl, zero_le_one⟩))).pow 2).div_const 8
  rw [max_eq_left (by
    have := mul_nonpos_of_nonpos_of_nonneg (U.slope_neg e _ e.corner_mem).le outside
    rw [mul_mul_mul_comm, e.dir_mul_self] at this
    linarith)] at ratio
  -- The first bulk monomial changes only at third order.
  have cubic : Tendsto (fun i => (U.height e (U.dist e) (q i) - U.height e (U.dist e) e.corner) / φ i ^ 2) l (𝓝 0) := by
    have bound := ((h.velocity.norm.pow 3).mul (h.scale.mono_right nhdsWithin_le_nhds)).const_mul M
    rw [mul_zero, mul_zero] at bound
    refine squeeze_zero_norm' ?_ bound
    filter_upwards [h.pos, h.tendsto (Metric.closedBall_mem_nhds _ hr)] with i pos near
    have taylor := (jet _ (U.light_mem_unit e ⟨(U.dist_mem e).1.le, le_rfl⟩)).taylor_re (v := q i - e.corner) 0 3
      (by norm_num) (by rwa [← dist_eq_norm])
    have flat := U.saddleDeriv_two_dist e
    rw [saddleDeriv, saddle_dist] at flat
    replace taylor : |U.height e (U.dist e) (q i) - U.height e (U.dist e) e.corner| ≤ M * ‖q i - e.corner‖ ^ 3 := by
      simpa [Finset.sum_range_succ, flat, re_exponent_zero, U.exponent_one e _ e.corner_mem,
        U.saddleWeight_corner] using taylor
    rw [norm_div, norm_div, Complex.norm_of_nonneg pos.le, norm_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
    exact taylor.trans_eq (by field_simp)
  refine Tendsto.congr' (h.pos.mono fun i pos => ?_) ((cubic.add ratio).trans_eq (by simp))
  dsimp only
  rw [← sub_div, ← zero_div (φ i), max_div_div_right pos.le, zero_div, overshoot]
  ring

/-- On a short segment from outside the corner to the point of frequency `φ`, every bulk term times the multiplier is
lower than the multiplier at the corner, by a multiple of `φ²`. Here `v` is a coordinate at the corner, and the
multiplier changes by `λ (b (v - 1)² - μ (v - 1))` to second order, with `μ = 2 b γ κ φ`. -/
theorem detour_low {v g : ℂ → ℂ} {γ κ b lam ρ : ℝ} (hv : HasDerivAt v (e.dir * γ : ℝ) e.corner)
    (hg : Tendsto g (𝓝 e.corner) (𝓝 b)) (path : Approach e (𝓝[>] 0) id e.path (κ * Complex.I))
    (hγ : 0 < γ) (hκ : 0 < κ) (hb : 0 < b) (hlam : 0 < lam) (hρ : 0 < ρ) :
    ∀ᶠ φ in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℂ,
      q = (e.corner + e.dir * κ * φ : ℝ) + t * (e.path φ - (e.corner + e.dir * κ * φ : ℝ)) →
        q ∈ Metric.ball (e.corner : ℂ) ρ ∧
        U.overshoot e q + lam * ((g q * (v q - v e.corner) ^ 2).re - 2 * b * (γ * κ) * φ * (v q - v e.corner).re) ≤
          -(lam * (b * (γ * κ * φ) ^ 2 / 2)) := by
  -- By compactness it is enough to look near one point `t` of the segment.
  refine eventually_forall_of_local isCompact_Icc fun t ht => ?_
  let q (z : ℝ × ℝ) : ℂ := (e.corner + e.dir * κ * z.1 : ℝ) + z.2 * (e.path z.1 - (e.corner + e.dir * κ * z.1 : ℝ))
  have fst : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 t) (𝓝[>] 0) := tendsto_fst
  have h : Approach e (𝓝[>] 0 ×ˢ 𝓝 t) Prod.fst q (e.dir * κ + t * (κ * Complex.I - e.dir * κ)) := by
    refine ⟨fst, ((tendsto_snd.ofReal.mul ((path.velocity.comp fst).sub_const _)).const_add _).congr' ?_⟩
    filter_upwards [fst self_mem_nhdsWithin] with z (pos : 0 < z.1)
    have := Complex.ofReal_ne_zero.2 pos.ne'
    simp only [q, Function.comp_apply, id]
    push_cast
    field_simp
    ring
  have re {f : ℝ × ℝ → ℂ} {w} (h : Tendsto f (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 w)) := (Complex.continuous_re.tendsto w).comp h
  -- Divided by `φ²`, the left side tends to `-λ b (γ κ)²`, whatever `t` is.
  have lim := (U.tendsto_overshoot e h (by cases e <;> simp [Edge.dir] <;> nlinarith [ht.2])).add
    (((re ((hg.comp h.tendsto).mul ((h.slope hv).pow 2))).sub
      ((re (h.slope hv)).const_mul (2 * b * (γ * κ)))).const_mul lam)
  have low := lim.eventually (gt_mem_nhds (show _ < -(lam * (b * (γ * κ) ^ 2 / 2)) by
    have : 0 < lam * (b * (γ * κ) ^ 2) := by positivity
    cases e <;> simp [Edge.dir, sq] <;> linarith))
  filter_upwards [low, h.pos, h.tendsto (Metric.ball_mem_nhds _ hρ)] with z low pos near p (eq : p = q z)
  simp only [Function.comp_apply, ← eq, div_pow, ← mul_div_assoc, ← Complex.ofReal_pow, Complex.div_ofReal_re] at low
  refine ⟨eq ▸ near, le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right low.le (sq_nonneg z.1)).trans_eq (by ring))⟩
  field_simp

end Sheet

end DelsarteLimit
