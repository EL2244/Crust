import DelsarteLimit.Contours.Detour
import DelsarteLimit.Ripples.Profile

/-! # A multiplier that is large only on a given arc (Lemma 11.2, and the start of Proposition 11.1)

Its exponent is `ψ = λ (H - μ v)`, where `v` is the coordinate of the edge and `H` is the profile. The tilt by `μ` moves
the critical point just outside the ring, as the paper's affine function `ℓ` does. First `λ` is chosen small, and then
`μ`. Our `ψ` has the opposite sign to the paper's. -/

noncomputable section

open Set Metric Real Filter Topology

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge)

/-- The test function is to be multiplied by `e^(N ψ)` on the right half of the ring and by `e^(-N ψ)` on the left. This
is smaller by `e^(-c N)` than at the corner of the edge `e`, wherever we have no other information. -/
structure Multiplier (θ₁ θ₂ ρ r c : ℝ) (ψ : ℂ → ℂ) : Prop where
  admissible : Admissible U.σ ρ ψ
  left_half : ∀ q ∈ quarter, -(ψ q).re ≤ (ψ e.corner).re - c
  other_edge : ∀ θ ∈ Icc 0 (e.other.maxFreq U.σ), (ψ (e.other.path θ)).re ≤ (ψ e.corner).re - c
  other_corner : ∀ q ∈ quarter, ‖q - e.other.corner‖ < 2 * r → (ψ q).re ≤ (ψ e.corner).re - c
  /-- Near the rest of the real axis, the right half outweighs the left. -/
  re_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, r ≤ |x - e.other.corner| → ∀ q ∈ ball (x : ℂ) ρ, 0 ≤ (ψ q).re
  /-- There is a contour that follows the given arc, and elsewhere keeps every bulk term small. -/
  bulk : ∃ L > 0, ∀ f K, Admissible U.σ ρ f → (∀ θ ∈ Icc θ₁ θ₂, ‖f (e.path θ)‖ ≤ K) →
    (∀ q ∈ quarter ∪ ball (e.corner : ℂ) ρ,
      (∀ x ∈ Icc (U.dist e) (1 / 2), U.height e x q - U.level e x + |(ψ q).re| ≤ (ψ e.corner).re - c) → ‖f q‖ ≤ K) →
    |flux U.σ f| ≤ L * K

/-- The function `λ (H - μ v)`. -/
def tilted (lam μ : ℝ) (v H : ℂ → ℂ) (q : ℂ) : ℂ := lam * (H q + (-μ : ℝ) * v q)

section

variable {U e} {σ ρ r B θ₁ θ₂ lam μ c y φ : ℝ} {v H : ℂ → ℂ} {q : ℂ}

theorem re_tilted (q : ℂ) : (tilted lam μ v H q).re = lam * ((H q).re - μ * (v q).re) := by
  simp [tilted, sub_eq_add_neg]

theorem norm_tilted_le (hlam : 0 ≤ lam) (hμ : μ ∈ Icc 0 1) (h : ‖H q‖ ≤ B ∧ ‖v q‖ ≤ B) :
    ‖tilted lam μ v H q‖ ≤ lam * (2 * B) := by
  rw [tilted, norm_mul, Complex.norm_of_nonneg hlam]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hlam
  rw [norm_mul, Complex.norm_real, norm_neg, norm_of_nonneg hμ.1]
  linarith [h.1, h.2, mul_le_of_le_one_left (norm_nonneg (v q)) hμ.2]

/-- A tilted profile is a multiplier if it is low on one contour: a segment from a real point `y` to the point of
frequency `φ`, followed by the rest of the edge. -/
theorem multiplier_tilted (chart : Chart U.σ ρ e v) (profile : Profile U.σ ρ r B θ₁ θ₂ e v H) (hρ : ρ ∈ Ioc 0 1)
    (hr : r ≤ 1) (hlam : 0 < lam) (hμ : 0 < μ) (hc : 0 < c) (tiny : μ + c < 1 / 2) (hφ : φ ∈ Icc 0 (e.maxFreq U.σ))
    (detour : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℂ, q = y + t * (e.path φ - y) →
      q ∈ ball (e.corner : ℂ) ρ ∧ U.overshoot e q + lam * ((H q).re - 1 + μ * (1 - (v q).re)) ≤ -(lam * c))
    (edge : ∀ θ ∈ Icc φ (e.maxFreq U.σ), θ ∉ Ioo θ₁ θ₂ → (H (e.path θ)).re - 1 + μ * (1 - (v (e.path θ)).re) ≤ -c) :
    U.Multiplier e θ₁ θ₂ ρ r (lam * c) (tilted lam μ v H) := by
  -- The real part is nearly `λ` at the corner, and is nonnegative on the quarter disc and near the real axis.
  have top : (tilted lam μ v H e.corner).re = lam * (1 - μ) := by simp [re_tilted, profile.corner, chart.corner]
  have room : lam / 2 ≤ (tilted lam μ v H e.corner).re - lam * c := by linarith [mul_lt_mul_of_pos_left tiny hlam]
  have nonneg {q} (h₀ : 0 ≤ (v q).re) (h : (v q).re / 2 ≤ (H q).re) : 0 ≤ (tilted lam μ v H q).re := by
    rw [re_tilted]
    exact mul_nonneg hlam.le (by linarith [mul_le_mul_of_nonneg_right (show μ ≤ 1 / 2 by linarith) h₀])
  have on_quarter {q} (hq : q ∈ quarter) : 0 ≤ (tilted lam μ v H q).re :=
    have h₀ := (chart.mem q (.inl hq)).1
    nonneg h₀ (by linarith [profile.le_re q hq])
  have near_axis (x) (hx : x ∈ Icc 0 1) (far q hq) :=
    nonneg (profile.near_axis x hx far q hq).1.le (profile.near_axis x hx far q hq).2.le
  refine
    { admissible := (profile.admissible.add (chart.admissible.const_mul _)).const_mul lam
      left_half q hq := by linarith [on_quarter hq]
      other_edge θ hθ := by rw [re_tilted (e.other.path θ), chart.other θ hθ, profile.other_edge θ hθ]; linarith
      other_corner q hq near := by
        rw [re_tilted q]
        linarith [mul_lt_mul_of_pos_left (profile.other_corner q near) hlam,
          mul_nonneg (mul_pos hlam hμ).le (chart.mem q (.inl hq)).1]
      re_nonneg := near_axis
      bulk := ⟨4, four_pos, fun f K hf arc low =>
        hf.abs_flux_le_of_detour (y := y) U.σ_mem hρ e hφ (fun t ht => ?_) fun θ hθ => ?_⟩ }
  · -- The bulk terms are small on the segment.
    obtain ⟨near, fall⟩ := detour t ht _ rfl
    refine ⟨near, low _ (.inr near) fun x hx => ?_⟩
    generalize y + t * (e.path φ - y) = q at near fall
    have far : r ≤ |e.corner - e.other.corner| := by cases e <;> simpa [Edge.corner, Edge.other] using hr
    rw [abs_of_nonneg (near_axis _ e.corner_mem far q near), top, re_tilted]
    linarith [U.le_overshoot e hx q]
  · -- They are small on the rest of the edge, off the arc.
    by_cases on_arc : θ ∈ Ioo θ₁ θ₂
    · exact arc θ (Ioo_subset_Icc_self on_arc)
    have mem : θ ∈ Icc 0 (e.maxFreq U.σ) := ⟨hφ.1.trans hθ.1, hθ.2⟩
    refine low _ (.inl (e.path_mem_quarter mem)) fun x hx => ?_
    rw [abs_of_nonneg (on_quarter (e.path_mem_quarter mem)), top, re_tilted]
    linarith [U.height_path_le_level e hx mem, mul_le_mul_of_nonneg_left (edge θ hθ on_arc) hlam.le]

end

/-- There are arbitrarily small multipliers, whose gain `c` outweighs what the zeroth term loses when its saddle
moves. -/
theorem exists_multiplier {θ₁ θ₂ ρ₀ : ℝ} (h₁ : 0 ≤ θ₁) (h : θ₁ < θ₂) (h₂ : θ₂ ≤ e.maxFreq U.σ) (hρ : 0 < ρ₀) :
    ∃ ρ ∈ Ioc 0 ρ₀, ∃ r > 0, ∀ θ > 0, ∀ C > 0, ∃ ψ, ∃ c > 0, U.Multiplier e θ₁ θ₂ ρ r c ψ ∧
      (∀ q ∈ quarter ∪ extendedHalfDisc ρ, ‖ψ q‖ ≤ θ) ∧ C * ‖deriv ψ e.corner‖ ^ 2 < c := by
  obtain ⟨ρ, hρ, r, hr, B, hB, v, H, chart, profile⟩ := exists_profile U.σ_mem e h₁ h h₂ (lt_min hρ one_pos)
  obtain ⟨γ, hγ, hv⟩ := chart.deriv
  obtain ⟨b, hb, g, hg, critical⟩ := profile.critical
  obtain ⟨κ, hκ, path⟩ := e.exists_speed
  refine ⟨ρ, ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩, r, hr.1, fun θ hθ C hC => ?_⟩
  -- The gain is of order `λ μ²` and the loss of order `λ² μ²`, so we choose `λ` small.
  have size : ∀ᶠ x in 𝓝[>] 0, x * (2 * B) < θ := eventually_lt_of_lt_at_zero (by fun_prop) (by simpa using hθ)
  have loss : ∀ᶠ x in 𝓝[>] 0, x * (8 * C * b * γ ^ 2) < 1 := eventually_lt_of_lt_at_zero (by fun_prop) (by simp)
  obtain ⟨lam, size, loss, (hlam : 0 < lam)⟩ := (size.and (loss.and self_mem_nhdsWithin)).exists
  -- Then we choose the frequency `φ` at which the contour joins the edge, and that determines `μ`.
  have tiny : ∀ᶠ φ in 𝓝[>] 0, 2 * b * (γ * κ) * φ + b * (γ * κ * φ) ^ 2 / 2 < 1 / 2 :=
    eventually_lt_of_lt_at_zero (by fun_prop) (by simp)
  have detour := U.detour_low e hv hg path hγ hκ hb hlam hρ.1
  have edge := profile.edge_low chart hv hg critical path hγ hκ hb
  obtain ⟨φ, detour, edge, tiny, φ₀, φ₁⟩ :=
    (detour.and (edge.and (tiny.and (Ioo_mem_nhdsGT (e.maxFreq_pos U.σ_mem.1))))).exists
  have relation : (2 * b * (γ * κ) * φ) ^ 2 = 8 * b * (b * (γ * κ * φ) ^ 2 / 2) := by ring
  have hμ : 0 < 2 * b * (γ * κ) * φ := by positivity
  have hc : 0 < b * (γ * κ * φ) ^ 2 / 2 := by positivity
  generalize 2 * b * (γ * κ) * φ = μ, b * (γ * κ * φ) ^ 2 / 2 = c at detour edge tiny relation hμ hc
  refine ⟨tilted lam μ v H, lam * c, by positivity, ?_,
    fun q hq => (norm_tilted_le hlam.le ⟨hμ.le, by linarith⟩ (profile.bounded q hq)).trans size.le, ?_⟩
  · refine multiplier_tilted (y := e.corner + e.dir * κ * φ) chart profile ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩ hr.2
      hlam hμ hc tiny ⟨φ₀.le, φ₁.le⟩ (fun t ht q eq => (detour t ht q eq).imp_right fun fall => ?_) edge
    rw [Complex.sub_re, show (v e.corner).re = 1 by rw [chart.corner, Complex.one_re]] at fall
    rw [critical, Complex.add_re, Complex.one_re]
    linarith
  · have slope : HasDerivAt (tilted lam μ v H) (-(lam * μ * γ * e.dir) : ℝ) e.corner :=
      (((profile.hasDerivAt_corner hv).fun_add (hv.const_mul ((-μ : ℝ) : ℂ))).const_mul (lam : ℂ)).congr_deriv
        (by push_cast; ring)
    rw [slope.deriv, Complex.norm_real, norm_eq_abs, sq_abs]
    calc _ = lam * c * (lam * (8 * C * b * γ ^ 2)) := by
          linear_combination C * lam ^ 2 * γ ^ 2 * relation + C * (lam * μ * γ) ^ 2 * e.dir_mul_self
      _ < _ := mul_lt_of_lt_one_right (by positivity) loss

end DelsarteLimit.Sheet
