import AaronsonAmbainis.Definitions.ProductSpaces
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.DecisionTree

/-!
# Functions with disjoint supports

Section 9 of the paper: the decision tree, rational degree and the polynomial compatibility conjecture.
-/

noncomputable section
namespace AaronsonAmbainis
open scoped Real

/-! ## The decision tree -/

/-- If two functions of degrees `A` and `B` are never nonzero together, then `π² A² B / 2` queries find, on every input,
one of the two that vanishes there. The values lie in real vector spaces, which includes complex ones. -/
def FindVanishing : Prop :=
  ∀ (Ω : ProductSpace) (U V : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (a : Ω → U) (b : Ω → V) (A B : ℕ),
    DegreeAtMost A a → DegreeAtMost B b → (∀ x, a x = 0 ∨ b x = 0) →
    ∃ t : QueryTree Ω Bool, t.DepthAtMost (π ^ 2 * A ^ 2 * B / 2) ∧ ∀ x, if t.eval x then b x = 0 else a x = 0

/-- At most one index is active on each leaf, and the tree outputs it. The index `k` is active if neither `a k` nor `b k`
vanishes identically on the leaf. -/
def QueryTree.Separates {Ω : ProductSpace} {K U V : Type} [Zero U] [Zero V]
    (t : QueryTree Ω K) (a : K → Ω → U) (b : K → Ω → V) : Prop :=
  ∀ x k, (∃ z ∈ t.leaf x, a k z ≠ 0) → (∃ z ∈ t.leaf x, b k z ≠ 0) → t.eval x = k

/-- The support of `a` is a union of subcubes of codimension at most `A`. -/
def SupportIsUnionOfSubcubes {Ω : ProductSpace} {U : Type} [Zero U] (A : ℕ) (a : Ω → U) : Prop :=
  ∀ x, a x ≠ 0 → ∃ S : Finset Ω.Coord, S.card ≤ A ∧ ∀ z : Ω, (∀ i ∈ S, z i = x i) → a z ≠ 0

/-- `a k` and `b j` have disjoint supports whenever `k < j`. -/
def HaveDisjointSupports {Ω : ProductSpace} {K U V : Type} [LT K] [Zero U] [Zero V]
    (a : K → Ω → U) (b : K → Ω → V) : Prop :=
  ∀ k j, k < j → ∀ x, a k x = 0 ∨ b j x = 0

/-- **Theorem 9.1(a).** Finite families of degrees `A` and `B` with disjoint supports are separated by a tree of depth
`π² A² B / 2`. -/
def SeparatingTree : Prop :=
  ∀ (Ω : ProductSpace) (K U V : Type) [LinearOrder K] [Finite K] [Nonempty K]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (a : K → Ω → U) (b : K → Ω → V) (A B : ℕ),
    (∀ k, DegreeAtMost A (a k)) → (∀ k, DegreeAtMost B (b k)) → HaveDisjointSupports a b →
    ∃ t : QueryTree Ω K, t.Separates a b ∧ t.DepthAtMost (π ^ 2 * A ^ 2 * B / 2)

/-- **Theorem 9.1(b).** With twice as many queries, fewer than `2 B` rounds suffice. -/
def SeparatingTreeInFewRounds : Prop :=
  ∀ (Ω : ProductSpace) (K U V : Type) [LinearOrder K] [Finite K] [Nonempty K]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (a : K → Ω → U) (b : K → Ω → V) (A B : ℕ),
    1 ≤ A → 1 ≤ B → (∀ k, DegreeAtMost A (a k)) → (∀ k, DegreeAtMost B (b k)) → HaveDisjointSupports a b →
    ∃ t : QueryTree Ω K, t.Separates a b ∧ ∀ x, t.queries x < π ^ 2 * A ^ 2 * B ∧ t.rounds x < 2 * B

/-- **Theorem 9.1(c).** If the first family has ordinary certificates of size `A`, then `A B` queries in `B` rounds suffice. -/
def SeparatingTreeForSubcubes : Prop :=
  ∀ (Ω : ProductSpace) (K U V : Type) [LinearOrder K] [Finite K] [Nonempty K]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (a : K → Ω → U) (b : K → Ω → V) (A B : ℕ),
    (∀ k, SupportIsUnionOfSubcubes A (a k)) → (∀ k, DegreeAtMost B (b k)) → HaveDisjointSupports a b →
    ∃ t : QueryTree Ω K, t.Separates a b ∧ ∀ x, t.queries x ≤ A * B ∧ t.rounds x ≤ B

/-! ## Rational degree -/

/-- **Corollary 9.2, the first bound:** `D(f) ≤ (π² / 2) ndeg(f)² ndeg(1 - f)`. -/
def NondeterministicDegreeBound : Prop :=
  ∀ (n A B : ℕ) (f : (Fin n → Bool) → Bool) (p q : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE p A → (∀ x, p x ≠ 0 ↔ f x = true) →
    HasCubeDegreeLE q B → (∀ x, q x ≠ 0 ↔ f x = false) →
    Complexity.HasDecisionTree f ⌊π ^ 2 * A ^ 2 * B / 2⌋₊

/-- **Corollary 9.2, the second bound:** `D(f) ≤ 5 rdeg(f)³`. -/
def RationalDegreeBound : Prop :=
  ∀ (n d : ℕ) (f : (Fin n → Bool) → Bool) (p q : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE p d → HasCubeDegreeLE q d → (∀ x, q x ≠ 0 ∧ p x / q x = if f x then 1 else 0) →
    Complexity.HasDecisionTree f (5 * d ^ 3)

/-! ## The polynomial compatibility conjecture -/

/-- `f` has degree at most `d` and norm one. -/
structure IsUnitPolynomial {Ω : ProductSpace} (d : ℕ) (f : Ω → ℂ) : Prop where
  degree : DegreeAtMost d f
  norm : Ω.law.ex (fun x => ‖f x‖ ^ 2) = 1

/-- **Proposition 9.3.** Take two distributions over polynomials of degree `d` and norm one, in which every coordinate has
expected influence at most `1 / (15 d⁴)`. Then some polynomial from the first and some polynomial from the second are
nonzero at a common point. Here the distributions have finite support. -/
def PolynomialCompatibility : Prop :=
  ∀ (Ω : ProductSpace) (d : ℕ) (F G : Law (Ω → ℂ)), 1 ≤ d →
    (∀ f ∈ F.support, IsUnitPolynomial d f) → (∀ i, F.ex (influence · i) ≤ 1 / (15 * d ^ 4)) →
    (∀ g ∈ G.support, IsUnitPolynomial d g) → (∀ i, G.ex (influence · i) ≤ 1 / (15 * d ^ 4)) →
    ∃ f ∈ F.support, ∃ g ∈ G.support, ∃ x, f x * g x ≠ 0

open MeasureTheory in
/-- **Proposition 9.3** for arbitrary distributions: `f` and `g` are random polynomials on any two probability spaces.
At some point, each of them is nonzero with positive probability. -/
def PolynomialCompatibilityForMeasures : Prop :=
  ∀ (Ω : ProductSpace) (d : ℕ) (S T : Type) [MeasurableSpace S] [MeasurableSpace T]
    (F : Measure S) (G : Measure T) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (f : S → Ω → ℂ) (g : T → Ω → ℂ), 1 ≤ d →
    (∀ s, IsUnitPolynomial d (f s)) →
    (∀ i, Integrable (fun s => influence (f s) i) F ∧ ∫ s, influence (f s) i ∂F ≤ 1 / (15 * d ^ 4)) →
    (∀ t, IsUnitPolynomial d (g t)) →
    (∀ i, Integrable (fun t => influence (g t) i) G ∧ ∫ t, influence (g t) i ∂G ≤ 1 / (15 * d ^ 4)) →
    ∃ x, 0 < F {s | f s x ≠ 0} ∧ 0 < G {t | g t x ≠ 0}

/-- The squared Fourier coefficient `|f̂(S)|²` of a complex function on the Boolean cube. -/
def fourierWeight {n : ℕ} (f : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℝ :=
  ‖(∑ x, f x * ∏ i ∈ S, if x i then -1 else 1) / 2 ^ n‖ ^ 2

open MeasureTheory in
/-- `F` is a distribution over polynomials of norm one and degree at most `d`, with expected influences at most `δ`. The
support is Mathlib's: the functions all of whose neighbourhoods have positive probability. -/
structure HasSmallInfluences {n : ℕ} (F : Measure ((Fin n → Bool) → ℂ)) (d : ℕ) (δ : ℝ) : Prop where
  norm : ∀ f ∈ F.support, ∑ S, fourierWeight f S = 1
  degree : ∀ f ∈ F.support, ∀ S, d < S.card → fourierWeight f S = 0
  influence : ∀ i, ∫ f, ∑ S with i ∈ S, fourierWeight f S ∂F ≤ δ

open MeasureTheory in
/-- **The conjecture in the Fourier terms of Austrin et al.** They ask for some finite abelian group and some
`δ(d) = 1 / poly(d)`. The group with two elements and `δ(d) = 1 / (15 d⁴)` will do. The distributions are arbitrary
probability measures on the space of functions. -/
def PolynomialCompatibilityConjecture : Prop :=
  ∀ (n d : ℕ) (F G : Measure ((Fin n → Bool) → ℂ)) [IsProbabilityMeasure F] [IsProbabilityMeasure G], 1 ≤ d →
    HasSmallInfluences F d (1 / (15 * d ^ 4)) → HasSmallInfluences G d (1 / (15 * d ^ 4)) →
    ∃ f ∈ F.support, ∃ g ∈ G.support, ∃ x, f x * g x ≠ 0

end AaronsonAmbainis
