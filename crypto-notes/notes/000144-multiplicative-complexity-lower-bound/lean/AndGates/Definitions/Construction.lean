import AndGates.Definitions

/-!
# The function that is hard on average

Construction 5.2, and the conditions on its parameters in Theorem 5.3. Theorem 5.1 can be read without this file.
Mathlib writes `a ⌈/⌉ b` for the quotient `a / b`, rounded up.
-/

noncomputable section

namespace AndGates

variable {n q m χ e : ℕ}

/-- The `m` bits of `x` from the position `start` on. Beyond its end, `x` is padded with zeros. -/
def slice (x : Vec n) (start m : ℕ) : Vec m := fun i => if h : start + i < n then x ⟨start + i, h⟩ else 0

/-- The value at `z` of the polynomial whose coefficients are the consecutive pieces of the string `x`. -/
def BinaryField.evalBits (K : BinaryField m) (x : Vec q) (z : K) : K :=
  ∑ j ∈ Finset.range (q ⌈/⌉ m), K.ofBits (slice x (j * m) m) * z ^ j

/-- The choices in **Construction 5.2**: three fields, and an element `θ` of large enough order. -/
structure Construction (q m χ e : ℕ) where
  E : BinaryField m
  K : BinaryField χ
  L : BinaryField (e * χ)
  /-- The identification of `Kᵉ` with `L`. -/
  join : (Fin e → K) ≃ₗ[𝔽₂] L
  θ : K
  order : q ⌈/⌉ χ ≤ orderOf θ

namespace Construction

variable (P : Construction q m χ e)

/-- Step 1: the hash `Λ_ω(x)` of `x` under the key `ω`. -/
def hash (ω : P.E × P.E) (x : Vec q) : P.K := P.K.ofBits (slice (P.E.ofBits.symm (ω.2 * P.E.evalBits x ω.1)) 0 χ)

/-- Step 2: the symbol `Ev_z(x)` at position `z` of the folded Reed–Solomon encoding of `x`. -/
def symbol (z : P.K) (x : Vec q) : Fin e → P.K := fun i => P.K.evalBits x (P.θ ^ i.val * z)

/-- Step 3: the hash chooses a symbol, and the output is the trace of its seventh power. -/
def output (ω : P.E × P.E) (x : Vec q) : 𝔽₂ := Algebra.trace 𝔽₂ P.L (P.join (P.symbol (P.hash ω x) x) ^ 7)

/-- The function itself, for `n = q + 2 m`. Its input is the string `x`, followed by the two halves of the key. -/
def function (w : Vec n) : 𝔽₂ := P.output (P.E.ofBits (slice w q m), P.E.ofBits (slice w (q + m) m)) (slice w 0 q)

end Construction

/-- The parameter `η` of Theorem 5.3. -/
def eta (χ τ : ℕ) : ℕ := 2 * (χ + τ) + 1

/-- The parameter `ξ` of Theorem 5.3. -/
def xi (χ s γ τ : ℕ) : ℕ := 2 * χ + eta χ τ + τ + 2 + γ * ((χ + s + eta χ τ + 2) ⌈/⌉ (χ - γ))

/-- The hypotheses of Theorem 5.3, written without logarithms. The paper's `r` is `e χ`, and its `k` is `e χ + s`. -/
structure Admissible (q m χ e s γ τ A : ℕ) : Prop where
  gates : q ≤ A
  slack : 2 * γ < χ
  room : e * χ + 2 * s ≤ q
  /-- (5.1) The key is long enough for the hash. -/
  seed : q * 2 ^ (χ + τ + 1) ≤ 2 ^ m
  /-- (5.2) The slack `γ` is large enough for list recovery. -/
  list : e * (q ⌈/⌉ χ) * 2 ^ τ ≤ 2 ^ γ
  /-- (5.3) The symbols are long enough for the square-root bound. -/
  rank : 2 * s + 2 * χ + 2 * eta χ τ + 4 ≤ e * (χ - 2 * γ)
  /-- (5.4) There are enough sets of `s` early gates. -/
  count : (s + 1) * 2 ^ (e * χ + s + 2 * (A - q) + 1 + xi χ s γ τ + τ) ≤ (q - (e * χ + s)).choose s

end AndGates
