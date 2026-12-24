import Mathlib
/-!
# Gowers norms, phases and non-classical polynomials

Everything else in the statements is Mathlib's. In particular `𝔼 x, f x` is the mean of `f` over all `x` of a finite type,
and `UnitAddCircle` is `ℝ/ℤ`.
-/

noncomputable section

open BigOperators ComplexConjugate

namespace GowersFour

variable {G : Type} [AddCommGroup G]

/-! ## Derivatives, polynomials and phases -/

/-- The derivative: `∂ h P x` is `P (x + h) - P x`. -/
scoped notation "∂" => fwdDiff

/-- The multiplicative derivative `Δ_h f`. -/
def Δ (h : G) (f : G → ℂ) (x : G) : ℂ := f (x + h) * conj (f x)

/-- A non-classical polynomial of degree at most 3 is a function into `ℝ/ℤ` whose fourth derivatives vanish. -/
def IsNonclassicalCubic (P : G → UnitAddCircle) : Prop := ∀ a b c d x, ∂ d (∂ c (∂ b (∂ a P))) x = 0

/-- `ω t` is `exp (2πi t / p)`, for `t` in `𝔽_p`. -/
abbrev ω {p : ℕ} [NeZero p] : AddChar (ZMod p) ℂ := ZMod.stdAddChar

/-- The function is bounded by 1 in absolute value. -/
def OneBounded {α : Type} (f : α → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

/-! ## Correlation and the Gowers norms -/

variable [Fintype G]

/-- The correlation of `f` with `g`. If `g` is the phase `ω^P`, this is `|𝔼 f(x) ω^(-P(x))|`. -/
def correlation (f g : G → ℂ) : ℝ := ‖𝔼 x, f x * conj (g x)‖

/-- The mean of `Δ_{h₁} ⋯ Δ_{h_k} f (x)` over `x` and the `k` directions. For `k ≥ 1` it is real and nonnegative. -/
def meanDerivative : ℕ → (G → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | k + 1, f => 𝔼 h, meanDerivative k (Δ h f)

/-- The Gowers `U^k` norm. -/
def gowersNorm (k : ℕ) (f : G → ℂ) : ℝ := ‖meanDerivative k f‖ ^ (1 / 2 ^ k : ℝ)

end GowersFour
