import Mathlib
/-!
# Definitions

Groups, bases, multisets, polynomials and permanents are Mathlib's. The paper's Z_q^n is `Fin n → ZMod q`. For multisets,
`A + B` and `∑ i, A i` are unions with multiplicity, and `U ≤ B` says that `U` is a submultiset of `B`.
-/
noncomputable section
namespace AdditiveBases
open Module

/-! ## Additive bases -/

/-- The multiset `B` is an *additive basis*: every element of the group is a subset sum of `B`. -/
def IsAdditiveBasis {Γ : Type*} [AddCommGroup Γ] (B : Multiset Γ) : Prop :=
  ∀ g : Γ, ∃ U ≤ B, U.sum = g

/-- The *pool*: the union of `k` bases of `Rⁿ`, with multiplicity. -/
def pool {R : Type*} [CommRing R] {n k : ℕ} (b : Fin k → Basis (Fin n) R (Fin n → R)) : Multiset (Fin n → R) :=
  ∑ i, ∑ j, {b i j}

/-- The union of any `k` bases of `Rⁿ` is an additive basis. -/
def BasesSuffice (R : Type*) [CommRing R] (n k : ℕ) : Prop :=
  ∀ b : Fin k → Basis (Fin n) R (Fin n → R), IsAdditiveBasis (pool b)

/-! ## Counting the members outside a subgroup -/

open Classical in
/-- The number of members of `B` that lie outside `H`, with multiplicity. -/
def outside {α : Type*} (H : Set α) (B : Multiset α) : ℕ := B.countP (· ∉ H)

/-- The number d(K) = (q₁ - 1) + ⋯ + (qₛ - 1) of a finite abelian p-group K ≅ Z_q₁ ⊕ ⋯ ⊕ Z_qₛ. It is defined as the least value
over all such decompositions. `DavenportWellDefined` says that a p-group has one, and that all of them give the same value. It
is used only for p-groups, where it is one less than Davenport's constant D(K). -/
def davenport (K : Type*) [AddCommGroup K] : ℕ :=
  sInf {d | ∃ (s : ℕ) (q : Fin s → ℕ), Nonempty (K ≃+ ((i : Fin s) → ZMod (q i))) ∧ d = ∑ i, (q i - 1)}

/-- The codimension of a subspace. -/
def codim {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (W : Submodule F V) : ℕ := finrank F (V ⧸ W)

/-! ## Linear forms -/

/-- The linear form `a₁x₁ + ⋯ + aₙxₙ` of a vector `a`. The space of linear forms is identified with that of the vectors. -/
def linearForm {σ R : Type*} [Fintype σ] [CommRing R] : (σ → R) →ₗ[R] MvPolynomial σ R :=
  Fintype.linearCombination R MvPolynomial.X

/-- The exponents of the monomial `x₁ʳ ⋯ xₙʳ`. -/
def allExponents (n r : ℕ) : Fin n →₀ ℕ := ∑ i, Finsupp.single i r

/-! ## Zero-sum cycles -/

/-- In the complete directed graph whose arc from `x` to `y` has the label `w x y`, some directed cycle has sum zero. A cycle
has at least two vertices, all distinct, and the index `i + 1` wraps around. -/
def HasZeroSumCycle {V Γ : Type*} [AddCommGroup Γ] (w : V → V → Γ) : Prop :=
  ∃ (k : ℕ) (c : Fin (k + 2) → V), Function.Injective c ∧ ∑ i, w (c i) (c (i + 1)) = 0

end AdditiveBases
