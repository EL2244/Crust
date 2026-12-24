import Mathlib
import Shared.Complexity.Definitions.TuringMachine
import Shared.Complexity.Definitions.Encoding

/-!
# Definitions

The first half says what it is to factor polynomials in a given time, and states the generalized Riemann hypothesis
and a weaker form of it. It is all that the main theorem refers to. The second half defines the colorings of Section 8.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

/-! ## Factoring on a Turing machine

A finite field is given by a prime `p` and a monic irreducible polynomial `h` modulo `p`. It is `AdjoinRoot h`, the
polynomials modulo `h`, and it has `p ^ h.natDegree` elements. -/

/-- A polynomial modulo `p` is written as the list of its coefficients, from the leading one down, each in binary. -/
def writeModP {p : ℕ} (g : (ZMod p)[X]) : List (Binary ℕ) := g.coeffList.map fun c => ⟨c.val⟩

/-- An element of the field is written as its remainder modulo `h`. -/
def writeElement {p : ℕ} {h : (ZMod p)[X]} (monic : h.Monic) (a : AdjoinRoot h) : List (Binary ℕ) :=
  writeModP (AdjoinRoot.modByMonicHom monic a)

/-- A polynomial over the field is written as the list of its coefficients. -/
def writePolynomial {p : ℕ} {h : (ZMod p)[X]} (monic : h.Monic) (f : (AdjoinRoot h)[X]) : List (List (Binary ℕ)) :=
  f.coeffList.map (writeElement monic)

/-- One deterministic Turing machine, given a field with `q` elements and a polynomial of degree `n ≥ 3` over it,
writes the polynomial as a product of irreducible factors in time `(T n · log q) ^ O(1)`. -/
def FactorsInTime (T : ℕ → ℝ) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ),
    ∀ (p : ℕ) (h : (ZMod p)[X]) (monic : h.Monic) (f : (AdjoinRoot h)[X]), p.Prime → Irreducible h → 3 ≤ f.natDegree →
      ∃ (factors : List (AdjoinRoot h)[X]) (t : ℕ),
        M.Outputs (encode (Binary.mk p, writeModP h, writePolynomial monic f))
          (encode (factors.map (writePolynomial monic))) t ∧
        (∀ g ∈ factors, Irreducible g) ∧ factors.prod = f ∧
        (t : ℝ) ≤ (T f.natDegree * Real.logb 2 ((p : ℝ) ^ h.natDegree)) ^ c

/-- Logarithms are to the base two. -/
def loglog (n : ℕ) : ℝ := Real.logb 2 (Real.logb 2 n)

/-! ## The generalized Riemann hypothesis -/

/-- The zeros of the Dedekind zeta function of `K` that have positive real part lie on the critical line.

Mathlib's `dedekindZeta` is the sum of a series, which converges only for `1 < s.re`. Here `ζ` is its analytic
continuation. There is exactly one (`Examples/Riemann.lean`), and for `K = ℚ` this is Mathlib's `RiemannHypothesis`. -/
def RiemannHypothesisFor (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ {s | 0 < s.re ∧ s ≠ 1} → (∀ s, 1 < s.re → ζ s = NumberField.dedekindZeta K s) →
    ∀ s, 0 < s.re → s ≠ 1 → ζ s = 0 → s.re = 1 / 2

/-- **The generalized Riemann hypothesis,** in the form that the paper assumes: for the Dedekind zeta functions of all
number fields. -/
def GRH : Prop := ∀ (K : Type) [Field K] [NumberField K], RiemannHypothesisFor K

/-- **The weaker hypothesis of Section 9.** One half-plane `1 - δ < s.re` is free of zeros of the Dedekind zeta
functions of all number fields. Under GRH, `δ = 1 / 2` will do. -/
def ZeroFreeHalfPlane : Prop :=
  ∃ δ > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K] (ζ : ℂ → ℂ), DifferentiableOn ℂ ζ {s | 0 < s.re ∧ s ≠ 1} →
    (∀ s, 1 < s.re → ζ s = NumberField.dedekindZeta K s) → ∀ s, 0 < s.re → s ≠ 1 → ζ s = 0 → s.re ≤ 1 - δ

/-! ## Closed configurations -/

/-- **Definition 8.1.** A coherent configuration of width `w` on the points `Ω`: a coloring of the tuples of length at
most `w` that cannot be refined by looking at their parts or by counting. The tuples of one length and one color form
a *class*. The colors of longer tuples play no part. -/
structure Configuration (Ω : Type) [Fintype Ω] (w : ℕ) where
  color : ∀ {s : ℕ}, (Fin s → Ω) → ℕ
  /-- The class of a tuple determines which of its entries are equal, -/
  equalities : ∀ {s} {u v : Fin s → Ω}, s ≤ w → color u = color v → ∀ i j, u i = u j ↔ v i = v j
  /-- the classes of its parts, -/
  parts : ∀ {s t} {u v : Fin s → Ω}, s ≤ w → t ≤ w → color u = color v → ∀ π : Fin t → Fin s,
    color (u ∘ π) = color (v ∘ π)
  /-- and the number of ways to extend it to a tuple of any given class. -/
  counts : ∀ {s} {u v : Fin s → Ω}, s < w → color u = color v → ∀ c,
    {a | color (Fin.snoc u a) = c}.ncard = {a | color (Fin.snoc v a) = c}.ncard

/-- For equivalence relations `E₁ ⊆ E₂`, the number of blocks of `E₁` in the block of `E₂` that contains `u`. -/
def index {α : Type} (E₁ E₂ : α → α → Prop) (u : α) : ℕ := {block : Set α | ∃ v, E₂ u v ∧ block = {x | E₁ v x}}.ncard

namespace Configuration

variable {Ω : Type} [Fintype Ω] {w s : ℕ} (X : Configuration Ω w)

/-- The class of the point `a` when the tuple `W` is fixed. -/
def classOver (W : Fin s → Ω) (a : Ω) : Set Ω := {a' | X.color (Fin.snoc W a') = X.color (Fin.snoc W a)}

/-- The class of the pair of tuples `(u, v)`, as a relation. -/
def classOfPair (u v : Fin s → Ω) (x y : Fin s → Ω) : Prop := X.color (Fin.append x y) = X.color (Fin.append u v)

open Relation in
/-- **Definition 8.2.** A configuration is `η`-closed if neither the permutation rule nor recursion applies to it. -/
structure IsClosed (η : ℝ) : Prop where
  /-- Fixing a point never singles out another point of its class. -/
  noMatchings : ∀ {s} (W : Fin s → Ω) (a a' : Ω), s + 2 ≤ w → a' ∈ X.classOver W a → a' ≠ a →
    X.classOver (Fin.snoc W a) a' ≠ {a'}
  /-- On a class of tuples, a second class of pairs joins either none or many of the blocks that a first one
  generates. -/
  largeIndex : ∀ {s} (u v₁ v₂ : Fin s → Ω), 3 * s ≤ w → X.color v₁ = X.color u → X.color v₂ = X.color u →
    let R₁ := X.classOfPair u v₁
    let R₂ := X.classOfPair u v₂
    let k := index (EqvGen R₁) (EqvGen fun x y => R₁ x y ∨ R₂ x y) u
    k = 1 ∨ (Fintype.card Ω : ℝ) ^ (1 - η) < k

/-- Every point is a class by itself. -/
def SeparatesPoints : Prop := ∀ a b : Ω, X.color ![a] = X.color ![b] → a = b

end Configuration

/-- At the width `w`, the three rules do not stop before they have told `n` points apart. -/
def WidthSuffices (η : ℝ) (w n : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (X : Configuration Ω w), Fintype.card Ω = n → X.IsClosed η → X.SeparatesPoints

end PolynomialFactoring
