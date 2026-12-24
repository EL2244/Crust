import Mathlib
import Shared.Probability.Fourier.Definitions
import Shared.Complexity.Definitions.RandomRestriction

/-!
# Boolean functions, sensitivity and random restrictions

These notions come from the shared library.

* `Cube.flipAt i x` is the point x with bit i flipped.
* `μ : Law α` is a finite distribution, with mean `μ.ex` and probability `μ.pr`. The uniform one is `unif α`.
* A `Restriction ι` gives each variable a value or leaves it free. Under `randomRestriction ι p`, each variable
  independently stays free with probability p, and otherwise gets a uniformly random value.
-/

namespace Majority
open Complexity Finset

/-- A Boolean function of the variables `ι`. It is `Monotone` in the usual sense, since `false < true`. -/
abbrev BoolFn (ι : Type) := (ι → Bool) → Bool

variable {ι : Type}

/-- The parity of the variables in `S`. Addition in the ring `Bool` is XOR. -/
def parity (S : Finset ι) : BoolFn ι := fun x => ∑ i ∈ S, x i

/-- The restricted function f|ρ. We keep the fixed variables as arguments, and it ignores them. -/
def restrict (f : BoolFn ι) (ρ : Restriction ι) : BoolFn ι := fun x => f (ρ.fill x)

variable [Fintype ι]

/-! ## Symmetric functions -/

/-- |x|, the number of ones. In `Bool`, 0 is `false` and 1 is `true`. -/
abbrev ones (x : ι → Bool) : ℕ := hammingNorm x

/-- MAJₙ: more than half of the bits are 1. -/
def majority (n : ℕ) : BoolFn (Fin n) := fun x => n < 2 * ones x

/-- At least `k` of the bits are 1. -/
def threshold (n k : ℕ) : BoolFn (Fin n) := fun x => k ≤ ones x

/-- The number of ones is divisible by `q`. -/
def divisible (n q : ℕ) : BoolFn (Fin n) := fun x => q ∣ ones x

/-- The second-lowest bit of the number of ones. -/
def secondBit (n : ℕ) : BoolFn (Fin n) := fun x => ones x / 2 % 2 = 1

/-- The symmetric function that has the value `v k` on the inputs with `k` ones. -/
def symmetricFn {n : ℕ} (v : Fin (n + 1) → Bool) : BoolFn (Fin n) := fun x => v (Fin.ofNat _ (ones x))

/-- `f` has one value on all inputs with k - 1 ones, and the other value on all inputs with k + 1 ones.
For 1 ≤ k < n, parity never does this, while majority does it at the middle. -/
def JumpsAt (f : BoolFn ι) (k : ℕ) : Prop := ∀ x y, ones x + 1 = k → ones y = k + 1 → f x ≠ f y

/-! ## Sensitivity -/

variable [DecidableEq ι]

/-- s_f(x), the number of bits whose flip changes the value of `f`. -/
def sensitivity (f : BoolFn ι) (x : ι → Bool) : ℕ := #{i | f (Cube.flipAt i x) ≠ f x}

/-- I[f], the mean of the sensitivity. -/
noncomputable def totalInfluence (f : BoolFn ι) : ℝ := (unif (ι → Bool)).ex fun x => sensitivity f x

/-- The score of `f` for the exponent `q` is the mean of s_f^q. -/
noncomputable def score (q : ℝ) (f : BoolFn ι) : ℝ := (unif (ι → Bool)).ex fun x => (sensitivity f x : ℝ) ^ q

end Majority
