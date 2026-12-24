import PermutedCodes.FunctionField.Genus

/-!
# The tower of Garcia and Stichtenoth: what we need of one level

Level `r` is the field `K(x₀, …, x_r)`, where each `x (i + 1)` follows `x i`. This file lists the properties that pass from
each level to the next. The tower is built in `Tower/Construction`, and its codes are computed in `Tower/Generator`.
-/

noncomputable section

namespace PermutedCodes.Tower

/-- The equation of the tower, `y ^ ℓ + y = x ^ ℓ / (x ^ (ℓ - 1) + 1)`. -/
def Follows {R : Type} [CommRing R] (ℓ : ℕ) (x y : R) : Prop := (y ^ ℓ + y) * (x ^ (ℓ - 1) + 1) = x ^ ℓ

/-- The monomial in `x 0, …, x r` whose exponents are the digits of `k` in base `ℓ`, the leading one unbounded. In the tower
it has a pole of order exactly `k` at infinity. -/
def mono {R : Type} [Monoid R] (ℓ : ℕ) (x : ℕ → R) : (r k : ℕ) → R
  | 0, k => x 0 ^ k
  | r + 1, k => mono ℓ x r (k / ℓ) * x (r + 1) ^ (k % ℓ)

/-- Level `r` of the tower. -/
structure Level (K : Type) [Field K] (ℓ r : ℕ) where
  F : Type
  [field : Field F]
  [constants : Algebra K F]
  [rationalFunctions : Algebra (RatFunc K) F]
  [isScalarTower : IsScalarTower K (RatFunc K) F]
  [functionField : FunctionField K F]
  x : ℕ → F
  follows : ∀ i < r, Follows ℓ (x i) (x (i + 1))
  /-- The only pole of `x 0`. -/
  infinity : Place K F
  degree_infinity : infinity.degree = 1
  poles_first : poles K (x 0) = Finsupp.single infinity ((ℓ : ℤ) ^ r)
  ord_infinity : ∀ i ≤ r, infinity.ord (x i) = -(ℓ : ℤ) ^ (r - i)
  deg_poles : ∀ i ≤ r, deg (poles K (x i)) = (ℓ : ℤ) ^ r
  genus : GenusAtMost K F (((ℓ : ℤ) ^ (r / 2 + 1) - 1) * ((ℓ : ℤ) ^ ((r + 1) / 2) - 1))
  /-- Every solution of the equations in `K` comes from a place. -/
  exists_place : ∀ a : ℕ → K, (∀ i < r, Follows ℓ (a i) (a (i + 1))) → ∃ P : Place K F, ∀ i ≤ r, P.HasValue (x i) (a i)
  /-- The functions whose only pole is at infinity have a common denominator. -/
  denominator : ∀ f, (∀ P ≠ infinity, f ∈ P.atLeast 0) →
    (x 0 ^ ℓ + x 0) ^ ℓ ^ (r + 1) * f ∈ Submodule.span K (Set.range (mono ℓ x r))

attribute [instance] Level.field Level.constants Level.rationalFunctions Level.isScalarTower Level.functionField

theorem Level.ord_first_nonneg {K : Type} [Field K] {ℓ r : ℕ} (L : Level K ℓ r) {P : Place K L.F} (finite : P ≠ L.infinity) :
    0 ≤ P.ord (L.x 0) := by
  simpa [finite.symm] using DFunLike.congr_fun L.poles_first P

/-- `K` has `ℓ ^ 2` elements, and `ℓ ≥ 8` is a power of two. -/
structure IsSquareField (K : Type) [Fintype K] (ℓ : ℕ) : Prop where
  pow : ∃ e ≥ 3, ℓ = 2 ^ e
  card : Fintype.card K = ℓ ^ 2

end PermutedCodes.Tower
