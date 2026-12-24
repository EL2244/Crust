import Mathlib

/-!
# What is needed of the curve

Think of a curve over `K` with `n` rational places `T`, of genus `O(n)`, and with one more place `Q` whose residue field
`L` is large. We use the functions that have no poles outside `T`. Such a function has *level* `j` if its poles have
order at most `j`. Multiplied by the `j`-th power of a local parameter `X`, it has a power series at each place of `T`,
and these form one power series with coefficients in `Fin n → K`. Its *value* is its residue at `Q`.

In the paper's notation, the functions of level `j` form the space `L(j T)`, the first `μ` coefficients are the jet of
multiplicity `μ`, which we call the *precision*, and the value is the evaluation at `Q`.

This file lists the properties of these functions that the rest of the proof uses. `Curve.lean` proves that there are
curves with these properties.
-/

noncomputable section

namespace RigidMatrices

open Finset PowerSeries

/-- A power series at each of `n` places. -/
abbrev Series (K : Type) (n : ℕ) : Type := PowerSeries (Fin n → K)

/-- The two series have the same first `μ` coefficients. -/
def Agree {R : Type} [Semiring R] (μ : ℕ) (f g : R⟦X⟧) : Prop := ∀ k < μ, coeff k f = coeff k g

/-- The constants of a family of curves. None of them depends on `n`. -/
structure CurveShape where
  /-- What the genus costs, in units of `n`. -/
  slack : ℕ
  /-- The degree of `Q` in units of `n`, up to the slack. -/
  degree : ℕ
  /-- The Frobenius map replaces `batch` conditions by `merged` conditions on functions of level `mergedLevel`. -/
  batch : ℕ
  merged : ℕ
  mergedLevel : ℕ
  /-- Their precision exceeds their level by about `steps` times the degree. -/
  steps : ℕ
  slack_pos : 0 < slack
  slack_le : 2 * slack ≤ degree

/-- At this level every element of `L` is the value of a function. -/
abbrev CurveShape.full (σ : CurveShape) : ℕ := σ.degree + σ.slack

/-- The level to which every claim can be shortened. -/
abbrev CurveShape.level (σ : CurveShape) : ℕ := σ.full + 2 * σ.slack

/-- The functions on a curve with `n` rational places and a place with residue field `L`. -/
structure CurveLaws (K : Type) [Field K] (σ : CurveShape) (n : ℕ) (L : Type) [Field L] where
  /-- `IsFunction j f y`: some function of level `j` has the power series `f` and the value `y`. -/
  IsFunction : ℕ → Series K n → L → Prop
  zero : ∀ j, IsFunction j 0 0
  const : ∀ a : K, ∃ y, IsFunction 0 (C fun _ => a) y
  sub : ∀ {j f g y z}, IsFunction j f y → IsFunction j g z → IsFunction j (f - g) (y - z)
  /-- Multiplicativity. -/
  mul : ∀ {i j f g y z}, IsFunction i f y → IsFunction j g z → IsFunction (i + j) (f * g) (y * z)
  /-- A function whose leading coefficients vanish has a lower level. -/
  shift : ∀ {j f y}, IsFunction (j + 1) (X * f) y ↔ IsFunction j f y
  /-- The inverse of the local parameter is a function. -/
  one : ∃ y, IsFunction 1 1 y
  /-- Uniqueness: a function with zeros and no poles is zero. -/
  unique : ∀ {f y}, IsFunction 0 f y → coeff 0 f = 0 → y = 0
  /-- A function of low level is determined by its value. -/
  injective : ∀ {f}, IsFunction σ.degree f 0 → f = 0
  /-- Interpolation: the leading coefficients can be prescribed. -/
  interpolate : ∀ α, ∃ f y, IsFunction σ.slack f y ∧ coeff 0 f = α
  /-- At a higher level, the value can be prescribed as well. -/
  interpolate_value : ∀ α y, ∃ f, IsFunction σ.full f y ∧ coeff 0 f = α
  /-- The coefficients of the componentwise linear maps in `merge`. -/
  mix : ℕ → ℕ → ℕ → Series K n
  /-- Change of multiplicity: many series agree with functions to a low precision if and only if a few combinations
  of them agree with functions to a high precision. -/
  merge : ∀ x : ℕ → Series K n,
    (∀ l < σ.batch, ∃ f y, IsFunction σ.level f y ∧ Agree (σ.level + σ.slack) f (x l)) ↔
      ∀ i < σ.merged, ∃ f y, IsFunction σ.mergedLevel f y ∧ Agree (σ.mergedLevel + σ.steps * σ.full + σ.slack) f
        (∑ l ∈ range σ.batch, ∑ k ∈ range (σ.level + σ.slack), C (coeff k (x l)) * mix i l k)

/-- For every `m` there is a curve of the shape `σ` with `Θ(m)` rational places, whose field `L` has size `2 ^ O(m)`. -/
def CurvesOfShape (K : Type) [Field K] (σ : CurveShape) : Prop :=
  ∃ C, ∀ m, 0 < m → ∃ (n : ℕ) (L : Type) (_ : Field L) (_ : Fintype L),
    m ≤ n ∧ n ≤ C * m ∧ Fintype.card L ≤ 2 ^ (C * n) ∧ Nonempty (CurveLaws K σ n L)

/-- There are curves over `K` on which batches as long as we like are merged at a fixed cost. -/
def HasCurves (K : Type) [Field K] : Prop :=
  ∃ few, ∀ many, ∃ σ : CurveShape, σ.merged ≤ few ∧ σ.steps ≤ few ∧ many ≤ σ.batch ∧ CurvesOfShape K σ

end RigidMatrices
