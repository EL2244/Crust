import Mathlib

/-! # Middle coefficients and short sums of values (Section 10) -/

noncomputable section

namespace RandomizedEncodings

open Finset MvPolynomial

/-- The middle coefficient of `H` is that of `(t₁ ⋯ tₘ) ^ (b - 1)`. -/
def middle {K : Type} [Field K] {m : ℕ} (b : ℕ) (H : MvPolynomial (Fin m) K) : K :=
  H.coeff (Finsupp.equivFunOnFinite.symm fun _ => b - 1)

/-- `φ` is an `L`-point functional: a fixed linear combination of at most `L` values. -/
def IsPointSum {K : Type} [Field K] {m : ℕ} (L : ℕ) (φ : MvPolynomial (Fin m) K → K) : Prop :=
  ∃ (P : Type) (s : Finset P) (c : P → K) (x : P → Fin m → K), #s ≤ L ∧ ∀ H, φ H = ∑ i ∈ s, c i * eval (x i) H

end RandomizedEncodings
