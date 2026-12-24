import Shared.Probability.Extractors.Definitions

/-!
# Two-source extractors: the definitions

A `Law α` is a probability distribution on `α`, and `X.prod Y` is the law of two independent samples.
`X.HasMinEntropy k` says that no outcome has probability above `2⁻ᵏ`, and `μ.UniformGiven A Z ε` that `(A, Z)` is
within statistical distance `ε` of `(U, Z)` for an independent uniform `U`.
-/

noncomputable section

namespace TwoSource

/-- The strings of `n` bits. -/
abbrev BitString (n : ℕ) : Type := Fin n → ZMod 2

variable {n n' m : ℕ}

/-- A two-source extractor for min-entropies `k` and `k'` with error `ε`, strong in the second source
(Definition 6.1): on independent sources, the output is `ε`-close to uniform given the second source. -/
def IsExtractor (Ext : BitString n → BitString n' → BitString m) (k k' ε : ℝ) : Prop :=
  ∀ (X : Law (BitString n)) (Y : Law (BitString n')), X.HasMinEntropy k → Y.HasMinEntropy k' →
    (X.prod Y).UniformGiven (fun (x, y) => Ext x y) (fun (_, y) => y) ε

/-- A two-source `τ`-non-malleable extractor for min-entropy `k` with error `ε`, strong in the second source
(Definition 12.1): the output is `ε`-close to uniform given the second source and the outputs on `τ` tampered inputs.
The two sources are tampered with separately, by functions of which at least one has no fixed point. -/
def IsNonMalleable (Ext : BitString n → BitString n → BitString m) (τ : ℕ) (k ε : ℝ) : Prop :=
  ∀ X Y : Law (BitString n), X.HasMinEntropy k → Y.HasMinEntropy k →
    ∀ f g : Fin τ → BitString n → BitString n, (∀ j, (∀ x, f j x ≠ x) ∨ ∀ y, g j y ≠ y) →
      (X.prod Y).UniformGiven (fun (x, y) => Ext x y) (fun (x, y) => (y, fun j => Ext (f j x) (g j y))) ε

/-- The min-entropy `2 ^ (C √(log n · log log n))` from which on the extractors work. -/
def threshold (C : ℝ) (n : ℕ) : ℝ := 2 ^ (C * √(Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))

end TwoSource
