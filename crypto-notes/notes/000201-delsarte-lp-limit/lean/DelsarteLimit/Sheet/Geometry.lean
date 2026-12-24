import Shared.ComplexAnalysis.Definitions

/-! # The quarter disc

The paper builds its ring as the image of a slit disc in the `q`-plane (Section 8). We stay in the `q`-plane, and so
never need to know that this map is one-to-one. By symmetry a quarter of the disc is enough. Its boundary has four
parts:

* the segment `[0, 1]`, which stands for the real axis between `b` and `a`;
* the arc from `1` to `i`, which stands for the inner edge of the ring;
* the slit from `0` to `i σ`, which stands for the outer edge;
* the *cut* from `i σ` to `i`, where the right half of the ring meets the left half. -/

noncomputable section

open Set Metric Real

namespace DelsarteLimit

/-- The closed quarter disc. -/
def quarter : Set ℂ := {q | 0 ≤ q.re ∧ 0 ≤ q.im ∧ ‖q‖ ≤ 1}

/-- The open right half of the disc. -/
def halfDisc : Set ℂ := {q | 0 < q.re ∧ ‖q‖ < 1}

/-- The interior of the quarter disc. -/
def openQuarter : Set ℂ := halfDisc ∩ {q | 0 < q.im}

/-- The half disc together with discs of radius `ρ` around the two corners `0` and `1`. -/
def extendedHalfDisc (ρ : ℝ) : Set ℂ := halfDisc ∪ ball 0 ρ ∪ ball 1 ρ

/-- The part of the imaginary axis above the slit. -/
def cut (σ : ℝ) : Set ℂ := {q | q.re = 0 ∧ σ ≤ q.im ∧ q.im ≤ 1}

/-- The edges of the ring. They also name the two sides of the MacWilliams identity: the terms of the sequence `A`, of
rate at most `1/2`, belong to the outer edge, and those of its dual `B` to the inner edge. -/
inductive Edge
  | inner
  | outer

namespace Edge

/-- The opposite edge. -/
def other : Edge → Edge
  | inner => outer
  | outer => inner

/-- The point where the edge meets the real axis. -/
def corner : Edge → ℝ
  | inner => 1
  | outer => 0

/-- The direction along the real axis that leads towards the edge. -/
def dir : Edge → ℝ
  | inner => 1
  | outer => -1

/-- The point of the edge that stands for the frequency `θ`. -/
def path : Edge → ℝ → ℂ
  | inner, θ => Complex.exp (θ * Complex.I)
  | outer, θ => (tan (θ / 2) : ℝ) * Complex.I

/-- The frequency at which the edge reaches the cut. -/
def maxFreq (σ : ℝ) : Edge → ℝ
  | inner => π / 2
  | outer => arcsin (2 * σ / (1 + σ ^ 2))

end Edge

/-- `f` is continuous on the quarter disc, and holomorphic and real on the half disc and within `ρ` of its corners. -/
structure Regular (ρ : ℝ) (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f quarter
  differentiableOn : DifferentiableOn ℂ f (extendedHalfDisc ρ)
  im_eq_zero : ∀ x : ℝ, (x : ℂ) ∈ extendedHalfDisc ρ → (f x).im = 0

/-- An integrand that is regular and is imaginary on the cut. Reflection in the two axes extends it to the whole
ring. -/
structure Admissible (σ ρ : ℝ) (f : ℂ → ℂ) : Prop extends Regular ρ f where
  re_cut : ∀ q ∈ cut σ, (f q).re = 0

/-- A quarter of `(1/i) ∮ f dq` around the ring, for an admissible `f`. We define it along the slit, but any path from
the real axis to the cut gives the same value. -/
def flux (σ : ℝ) (f : ℂ → ℂ) : ℝ := (segmentIntegral f 0 (σ * Complex.I)).im

end DelsarteLimit
