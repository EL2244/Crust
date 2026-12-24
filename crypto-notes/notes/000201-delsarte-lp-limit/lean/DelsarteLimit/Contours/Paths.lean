import DelsarteLimit.Contours.Definitions
import DelsarteLimit.Sheet.Regular
import Shared.ComplexAnalysis.Goursat

/-! # Moving a path of integration in the quarter disc

A loop around the ring corresponds to a path from the real axis to the cut. By Cauchy's theorem and symmetry, the
imaginary part of the integral is the same for all such paths. To allow for a pole on the real axis, we let paths start
only in an interval `[a, b]`.

We never integrate along a curve. The integral from a point to the cut is a function of that point, `fluxFrom`, and to
follow a path is to bound the change of this function along it. -/

noncomputable section

open Set Metric Real Filter Topology

namespace DelsarteLimit

/-- The quarter disc without the real points outside `[a, b]`. -/
def region (a b : ℝ) : Set ℂ := {q ∈ quarter | q.im = 0 → q.re ∈ Icc a b}

/-- Like an admissible function, but with no condition at the real points outside `[a, b]`. -/
structure Integrand (σ a b : ℝ) (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f (region a b)
  differentiableOn : DifferentiableOn ℂ f openQuarter
  im_real : ∀ q ∈ region a b, q.im = 0 → (f q).im = 0
  re_cut : ∀ q ∈ cut σ, (f q).re = 0

/-- The imaginary part of the integral from `q` to the cut. -/
def fluxFrom (σ : ℝ) (f : ℂ → ℂ) (q : ℂ) : ℝ := (segmentIntegral f q (σ * Complex.I)).im

variable {σ ρ a b x y K : ℝ} {f : ℂ → ℂ} {p q r : ℂ}

theorem openQuarter_subset_region : openQuarter ⊆ region a b :=
  fun _ h => ⟨openQuarter_subset_quarter h, fun e => (ne_of_gt h.2 e).elim⟩

theorem mem_region_of_im_pos (hq : q ∈ quarter) (h : 0 < q.im) : q ∈ region a b := ⟨hq, fun e => (h.ne' e).elim⟩

theorem re_mem_of_mem_quarter (hq : q ∈ quarter) : q.re ∈ Icc 0 1 := ⟨hq.1, (Complex.re_le_norm q).trans hq.2.2⟩

theorem mem_region_unit (hq : q ∈ quarter) : q ∈ region 0 1 := ⟨hq, fun _ => re_mem_of_mem_quarter hq⟩

theorem ofReal_mem_region (hx : x ∈ Icc 0 1) (h : x ∈ Icc a b) : (x : ℂ) ∈ region a b :=
  ⟨ofReal_mem_quarter hx, fun _ => h⟩

/-- The tip of the slit, where the cut begins. -/
theorem tip_mem_region (hσ : σ ∈ Ioc 0 1) : σ * Complex.I ∈ region a b :=
  mem_region_of_im_pos (mul_I_mem_quarter ⟨hσ.1.le, hσ.2⟩) (by simpa using hσ.1)

theorem segment_re (p q : ℂ) (t : ℝ) : (p + t * (q - p)).re = (1 - t) * p.re + t * q.re := by simp; ring

theorem segment_im (p q : ℂ) (t : ℝ) : (p + t * (q - p)).im = (1 - t) * p.im + t * q.im := by simp; ring

theorem norm_sub_le_two (hp : p ∈ quarter) (hq : q ∈ quarter) : ‖p - q‖ ≤ 2 := by
  linarith [norm_sub_le p q, hp.2.2, hq.2.2]

theorem segment_mem_quarter (hp : p ∈ quarter) (hq : q ∈ quarter) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p + t * (q - p) ∈ quarter :=
  convex_quarter.add_ofReal_mul_sub_mem hp hq ht

theorem convex_region : Convex ℝ (region a b) := by
  refine Complex.convex_of_segment fun p hp q hq t ht => ⟨segment_mem_quarter hp.1 hq.1 ht, ?_⟩
  obtain ⟨⟨-, p₂, -⟩, p₄⟩ := hp
  obtain ⟨⟨-, q₂, -⟩, q₄⟩ := hq
  obtain ⟨t₀, t₁⟩ := ht
  -- If a point between the ends is real, then so are both ends.
  rcases t₀.eq_or_lt with rfl | t₀
  · simpa using p₄
  rcases t₁.eq_or_lt with rfl | t₁
  · simpa using q₄
  rw [segment_re, segment_im]
  intro h
  obtain ⟨_, _⟩ := p₄ (by nlinarith)
  obtain ⟨_, _⟩ := q₄ (by nlinarith)
  constructor <;> nlinarith

/-- Cauchy's theorem in the quarter disc. -/
theorem segmentIntegral_add_region (cont : ContinuousOn f (region a b)) (hf : DifferentiableOn ℂ f openQuarter)
    (hp : p ∈ region a b) (hq : q ∈ region a b) (hr : r ∈ region a b) :
    segmentIntegral f p q + segmentIntegral f q r = segmentIntegral f p r := by
  obtain ⟨_, centre⟩ := openQuarter_nonempty
  exact hf.segmentIntegral_add_of_continuousOn convex_openQuarter cont convex_region (openQuarter_subset_region centre)
    (fun z hz t ht => segment_mem_openQuarter hz.1 centre ⟨ht.1, ht.2.le⟩) hp hq hr

theorem Admissible.integrand (hf : Admissible σ ρ f) (hρ : 0 < ρ) : Integrand σ 0 1 f where
  continuousOn := hf.continuousOn.mono fun _ h => h.1
  differentiableOn := hf.differentiableOn.mono fun _ h => halfDisc_subset h.1
  im_real q hq h := by
    rw [show q = q.re from Complex.ext rfl h]
    exact hf.im_eq_zero _ (ofReal_mem_extendedHalfDisc hρ (hq.2 h))
  re_cut := hf.re_cut

/-- If `f(z) dz` is real along a segment, then so is its integral. -/
theorem im_segmentIntegral_eq_zero (h : ∀ t ∈ Icc (0 : ℝ) 1, ((q - p) * f (p + t * (q - p))).im = 0) :
    (segmentIntegral f p q).im = 0 := by
  simp only [← uIcc_of_le (zero_le_one' ℝ), ← Complex.conj_eq_iff_im] at h ⊢
  rw [segmentIntegral, ← intervalIntegral.integral_const_mul, ← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr h

theorem im_segmentIntegral_ofReal {S : Set ℂ} (hS : Convex ℝ S) (real : ∀ s : ℝ, (s : ℂ) ∈ S → (f s).im = 0)
    (hx : (x : ℂ) ∈ S) (hy : (y : ℂ) ∈ S) : (segmentIntegral f x y).im = 0 :=
  im_segmentIntegral_eq_zero fun t ht => by
    have := real (x + t * (y - x))
    push_cast at this
    simp [this (hS.add_ofReal_mul_sub_mem hx hy ht)]

namespace Integrand

variable (hf : Integrand σ a b f) (hσ : σ ∈ Ioc 0 1)
include hf hσ

theorem fluxFrom_eq_add (hp : p ∈ region a b) (hq : q ∈ region a b) :
    fluxFrom σ f p = (segmentIntegral f p q).im + fluxFrom σ f q :=
  (congrArg Complex.im (segmentIntegral_add_region hf.continuousOn hf.differentiableOn hp hq (tip_mem_region hσ))).symm

/-- One straight step of a path. -/
theorem abs_fluxFrom_le (hp : p ∈ region a b) (hq : q ∈ region a b)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (p + t * (q - p))‖ ≤ K) : |fluxFrom σ f p| ≤ K * ‖q - p‖ + |fluxFrom σ f q| := by
  rw [hf.fluxFrom_eq_add hσ hp hq]
  linarith [abs_add_le (segmentIntegral f p q).im (fluxFrom σ f q), Complex.abs_im_le_norm (segmentIntegral f p q),
    segmentIntegral.norm_le h]

/-- The integral to the cut is a primitive of `-f`, up to the boundary. -/
theorem hasDerivWithinAt_segmentIntegral (hq : q ∈ region a b) :
    HasDerivWithinAt (segmentIntegral f · (σ * Complex.I)) (-f q) (region a b) q := by
  have start : HasDerivWithinAt (fun p => segmentIntegral f q p) (f q) (region a b) q := by
    simp only [segmentIntegral.eq_curveIntegral]
    exact HasFDerivWithinAt.curveIntegral_segment_source convex_region
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.comp_continuousOn hf.continuousOn) hq
  exact (start.const_sub _).congr_of_mem (fun p hp => eq_sub_of_add_eq'
    (segmentIntegral_add_region hf.continuousOn hf.differentiableOn hq hp (tip_mem_region hσ))) hq

/-- A smooth stretch of a path. -/
theorem abs_fluxFrom_sub_le {γ γ' : ℝ → ℂ} (hxy : x ≤ y) (inside : MapsTo γ (Icc x y) (region a b))
    (smooth : ∀ t ∈ Icc x y, HasDerivAt γ (γ' t) t) (h : ∀ t ∈ Icc x y, ‖f (γ t)‖ * ‖γ' t‖ ≤ K) :
    |fluxFrom σ f (γ y) - fluxFrom σ f (γ x)| ≤ K * (y - x) :=
  (Complex.abs_im_le_norm (_ - _)).trans <| norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf.hasDerivWithinAt_segmentIntegral hσ (inside ht)).comp t (smooth t ht).hasDerivWithinAt inside)
    (fun t ht => by simpa using h t (Ico_subset_Icc_self ht)) y ⟨hxy, le_rfl⟩

/-- A path may start anywhere in `[a, b]`. -/
theorem fluxFrom_ofReal (hx : (x : ℂ) ∈ region a b) (hy : (y : ℂ) ∈ region a b) : fluxFrom σ f x = fluxFrom σ f y := by
  rw [hf.fluxFrom_eq_add hσ hx hy, im_segmentIntegral_ofReal convex_region (fun _ h => hf.im_real _ h rfl) hx hy,
    zero_add]

/-- A path may end anywhere on the cut. -/
theorem fluxFrom_cut (hq : q ∈ cut σ) : fluxFrom σ f q = 0 := by
  obtain ⟨re, low, high⟩ := hq
  refine im_segmentIntegral_eq_zero fun t ht => ?_
  have mem : q + t * (σ * Complex.I - q) ∈ cut σ := by
    refine ⟨by simp [re], ?_, ?_⟩ <;>
      (rw [segment_im, show (σ * Complex.I).im = σ by simp]; nlinarith [ht.1, ht.2, hσ.2])
  simp [hf.re_cut _ mem, re]

end Integrand

/-- The flux may be computed from any real point. -/
theorem Admissible.flux_eq (hf : Admissible σ ρ f) (hρ : 0 < ρ) (hσ : σ ∈ Ioc 0 1) (hx : x ∈ Icc 0 1) :
    flux σ f = fluxFrom σ f x :=
  (hf.integrand hρ).fluxFrom_ofReal (x := 0) hσ (ofReal_mem_region (by simp) (by simp)) (ofReal_mem_region hx hx)

end DelsarteLimit
