import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Probability.Gaussian.Definitions
import WhiteBox.Definitions.Generators

/-!
# Modular lookups and the LWE assumption (Section 9)

The shared library's `num y` is the word `y` read as a number in binary, and its `bin b n` is the word of the lowest `b`
binary digits of `n`.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-! ## The two operations -/

/-- Addition modulo an odd number `q`, adjusted so that it is a Latin square on `0, …, q`. The paper writes `∞` for `q`. -/
def addOdd (q y s : ℕ) : ℕ :=
  if y = s then q else if s = q then 2 * y % q else if y = q then 2 * s % q else (y + s) % q

/-- The operation is addition modulo `2 ^ b`, or the adjusted addition modulo `2 ^ b - 1`. -/
def Operation.IsModular {b : ℕ} (op : Operation b) : Prop :=
  (∀ y s, num (op.combine y s) = (num y + num s) % 2 ^ b) ∨
    ∀ y s, num (op.combine y s) = addOdd (2 ^ b - 1) (num y) (num s)

/-! ## The assumption -/

/-- The length `b = ⌈log₂ t⌉²` of a word. The maximum only keeps the first three values of `t` from being degenerate. -/
def wordLength (t : ℕ) : ℕ := max 2 (Nat.clog 2 t ^ 2)

/-- The modulus `Q`. -/
def modulus (t : ℕ) : ℕ := 2 ^ wordLength t * (2 ^ wordLength t - 1)

instance (t : ℕ) : NeZero (modulus t) :=
  ⟨Nat.mul_ne_zero (by positivity) (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (by unfold wordLength; omega)))⟩

/-- LWE modulo `Q`, with `t` unknowns, `N + 1 = 2bt + 2t + 1` samples and the noise `χ`. -/
def lweProblem (t : ℕ) (χ : Law ℤ) := lwe (modulus t) t (2 * wordLength t * t + 2 * t + 1) (χ.map Int.cast)

/-- The binary digits of a residue. -/
def digits {q : ℕ} [NeZero q] (x : ZMod q) : Str (Nat.clog 2 q) := bin _ x.val

/-- **Search LWE:** every efficient adversary has negligible probability of finding `z` from `(A, A z + e)`. Residues are
written in binary. -/
def SearchLWE (s : Setting) (χ : ℕ → Law ℤ) : Prop :=
  ∀ c : ℕ, s.Unpredictable (fun t => (lweProblem t (χ t)).planted.map fun ((A, y), z) =>
    ((fun i j => digits (A i j), fun i => digits (y i)), fun j => digits (z j))) fun t => 1 / t ^ c

/-- The discrete Gaussian with density proportional to `exp (-x² / 2t²)`, truncated to `[-t², t²]`. -/
def gaussianNoise (t : ℕ) : Law ℤ := truncatedGaussian t (t ^ 2)

/-- Noise of polynomial size that can be sampled in polynomial time, up to a negligible error. -/
structure IsSmallNoise (χ : ℕ → Law ℤ) : Prop where
  bounded : ∃ c : ℕ, ∀ t, ∀ e ∈ (χ t).support, e.natAbs ≤ t ^ c + c
  samplable : ∃ χ' : ℕ → Law ℤ, Samplable χ' ∧ Negligible fun t => statDist (χ t) (χ' t)

end WhiteBox
