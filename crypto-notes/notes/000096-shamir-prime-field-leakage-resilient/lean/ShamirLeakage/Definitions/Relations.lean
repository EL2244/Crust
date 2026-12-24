import Mathlib

/-!
# Polynomial relations among the shares

These definitions are needed only to read two of the statements, `Expansion` and `FewLargeRelations`.

A party is named by its evaluation point `z`, so the parties form a finite set `I` of field elements. The secret has
been absorbed into the leakage functions, so the shares are the values `f.eval z` of a uniform polynomial `f` of degree
less than `k`. Divisions of natural numbers round down, and `𝔼` is the average over a finite type.
-/

noncomputable section

namespace ShamirLeakage

open Polynomial Finset BigOperators

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ}

/-! ## Averages and phases -/

/-- The character that draws an element `y` of the prime field on the unit circle, at `e y = exp (2 π i y / p)`. -/
def e : AddChar (ZMod p) ℂ := ZMod.stdAddChar

/-- The inner product of `ψ` with the polynomial phase `x ↦ e(P(x))`. -/
def corr (ψ : ZMod p → ℂ) (P : (ZMod p)[X]) : ℂ := 𝔼 x, ψ x * e (-P.eval x)

/-- The paper's `Λ(ψ)`: each party applies a function to its share, and the product is averaged over the sharings. -/
def productMean (I : Finset (ZMod p)) (k : ℕ) (ψ : ZMod p → ZMod p → ℂ) : ℂ :=
  𝔼 a : Fin k → ZMod p, ∏ z ∈ I, ψ z (∑ j, a j * z ^ j.val)

/-- A `(d, k)`-configuration: removing `d` groups of `k / 8` parties leaves at most `k`, and the prime exceeds both
`k` and the number of parties. -/
structure IsConfiguration (I : Finset (ZMod p)) (d k : ℕ) : Prop where
  card_le : #I ≤ k + d * (k / 8)
  card_lt : #I < p
  lt_prime : k < p

/-! ## Relations -/

/-- A polynomial of degree at most `d` without constant term. -/
def IsPhase (d : ℕ) (P : (ZMod p)[X]) : Prop := P.natDegree ≤ d ∧ P.coeff 0 = 0

/-- The vector `v` is orthogonal, on `I`, to all multiples of `q` of degree less than `s`. -/
def Orthogonal (I : Finset (ZMod p)) (v : ZMod p → ZMod p) (q : (ZMod p)[X]) (s : ℕ) : Prop :=
  ∀ u : (ZMod p)[X], q ∣ u → u.natDegree < s → ∑ z ∈ I, v z * u.eval z = 0

/-- A relation of degree `d` among the shares: the paper's admissible tuple, together with a modulus for it. The sum
over the parties of `poly z` at the share `f(z)` need not be constant, but it depends only on the top `k / 100`
coefficients of `f` and its remainder by the modulus. -/
structure Relation (I : Finset (ZMod p)) (d k : ℕ) where
  poly : ZMod p → (ZMod p)[X]
  modulus : (ZMod p)[X]
  isPhase : ∀ z, IsPhase d (poly z)
  modulus_ne_zero : modulus ≠ 0
  modulus_le : modulus.natDegree ≤ k / 100
  orthogonal : ∀ j, Orthogonal I (fun z => (poly z).coeff j) modulus (j * k - k / 100)

namespace Relation

/-- Two relations that differ at only a few parties count as one. -/
def Equivalent (R R' : Relation I d k) : Prop := #{z ∈ I | R.poly z ≠ R'.poly z} ≤ k / 50

/-- The paper's `M_R(ψ)`: what `Λ(ψ)` becomes when each function, except at the roots of the modulus, is replaced by
its orthogonal projection onto that party's phase. -/
def term (R : Relation I d k) (ψ : ZMod p → ZMod p → ℂ) : ℂ :=
  productMean I k fun z x => if R.modulus.eval z = 0 then ψ z x else corr (ψ z) (R.poly z) * e ((R.poly z).eval x)

/-- The relation is `C`-large for `ψ`. -/
def IsLarge (R : Relation I d k) (C : ℝ) (ψ : ZMod p → ZMod p → ℂ) : Prop := (2 : ℝ) ^ (-((C + 1) * k)) ≤ ‖R.term ψ‖

end Relation

/-- Up to equivalence, `𝓡` lists no relation twice, and it lists every relation that is `C`-large for `ψ`. -/
structure ListsLarge (𝓡 : Finset (Relation I d k)) (C : ℝ) (ψ : ZMod p → ZMod p → ℂ) : Prop where
  distinct : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R.Equivalent R' → R = R'
  complete : ∀ R : Relation I d k, R.IsLarge C ψ → ∃ R' ∈ 𝓡, R.Equivalent R'

/-- The paper's `Expansion(d, C)`: up to `2 ^ (-C k)`, the average of a product of bounded functions of the shares is
the sum of the terms of the large relations of degree `d`. -/
def ExpansionHolds (d : ℕ) (C : ℝ) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k →
    ∀ ψ : ZMod p → ZMod p → ℂ, (∀ z x, ‖ψ z x‖ ≤ 1) →
    ∀ 𝓡 : Finset (Relation I d k), #𝓡 ≤ (2 : ℝ) ^ (k / 2 : ℝ) → ListsLarge 𝓡 C ψ →
      ‖productMean I k ψ - ∑ R ∈ 𝓡, R.term ψ‖ ≤ (2 : ℝ) ^ (-(C * k))

end ShamirLeakage
