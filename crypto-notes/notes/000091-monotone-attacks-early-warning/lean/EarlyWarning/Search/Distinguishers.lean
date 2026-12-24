import EarlyWarning.Background.Parameters

/-!
# Distinguishers that read only the first `k + J` rows

The hybrid argument produces such distinguishers, and the nine rows that they do not read are what turns them into decoders.
-/

noncomputable section
namespace EarlyWarning
open Matrix

abbrev TopRow := Fin k ⊕ Fin J

/-- The first `k + J` rows of `X` and of the syndrome. -/
abbrev TopRows := Matrix TopRow (Fin k) 𝔽 × (TopRow → 𝔽)

/-- `X s + (s', 0)`, for `e = (s, s')`. -/
def topSyndrome (X : Matrix TopRow (Fin k) 𝔽) (e : ErrorVector) : TopRow → 𝔽 := X *ᵥ (e ∘ .inl) + Sum.elim (e ∘ .inr) 0

/-- The probability `α₁(e)` that `D` accepts the syndrome of `e`. -/
def acceptsSyndrome (D : TopRows → Law Bool) (e : ErrorVector) : ℝ :=
  (unif (Matrix TopRow (Fin k) 𝔽)).ex fun X => (D (X, topSyndrome X e)).pr (· = true)

/-- The probability `α₀` that `D` accepts a uniform vector. -/
def acceptsUniform (D : TopRows → Law Bool) : ℝ := (unif TopRows).ex fun x => (D x).pr (· = true)

end EarlyWarning
