import AdditiveBases.Definitions
/-!
# The statements

The results of the paper, in its order. Where the paper assumes `n ≥ 1` and the result also holds for `n = 0`, the assumption
is left out. Mathlib defines p-groups in multiplicative notation, hence `IsPGroup p (Multiplicative Γ)`.
-/
namespace AdditiveBases
open Function Module

/-! ## 1. Introduction -/

/-- **The additive basis conjecture** of Jaeger, Linial, Payan and Tarsi. For every prime `p`, some number of bases of
Z_p^n suffices in every dimension. -/
def AdditiveBasisConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ n : ℕ, BasesSuffice (ZMod p) n c

/-- **Theorem 1.1.** For a prime power `q`, the union of any `2(q - 1)` bases of Z_q^n is an additive basis. -/
def UnionOfBases : Prop :=
  ∀ q n : ℕ, IsPrimePow q → BasesSuffice (ZMod q) n (2 * (q - 1))

/-- If the bases are all equal, the number needed is exactly `q - 1`. So Theorem 1.1 is within a factor of 2 of the best
possible. -/
def EqualBases : Prop :=
  ∀ q n k : ℕ, 2 ≤ q → 1 ≤ n → ∀ b : Basis (Fin n) (ZMod q) (Fin n → ZMod q),
    (IsAdditiveBasis (pool fun _ : Fin k => b) ↔ q - 1 ≤ k)

/-- The ring Z_q cannot be replaced by the field F_q. Unless `q` is prime, no number of bases suffices there. -/
def FailsOverOtherFields : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ¬ (Fintype.card F).Prime → ∀ n k : ℕ, 1 ≤ n → ¬ BasesSuffice F n k

/-- **The conjecture of Nagy, Pach and Tomon**, for a field `F` of order `p ^ α`. The coefficients are 0 and the members of a
basis `r` of `F` over the prime field. Then any `2(p - 1)α` bases of `Fⁿ` suffice. -/
def BasesOverFiniteFields : Prop :=
  ∀ (p α n : ℕ) (F : Type) [Field F] [Algebra (ZMod p) F], p.Prime → ∀ r : Basis (Fin α) (ZMod p) F,
    ∀ (b : Fin (2 * (p - 1) * α) → Basis (Fin n) F (Fin n → F)) (w : Fin n → F),
      ∃ c : Fin (2 * (p - 1) * α) → Fin n → F, (∀ i j, c i j = 0 ∨ c i j ∈ Set.range r) ∧ ∑ i, ∑ j, c i j • b i j = w

/-- Where the question comes from. A multigraph with `2(p - 1)` edge-disjoint spanning trees, or other connected spanning
subgraphs, can be oriented with any out-degrees modulo `p` that have the right sum. To orient an edge is to choose one of its
ends as its tail. -/
def Orientations : Prop :=
  ∀ (p : ℕ) (V E : Type) [Fintype V] [Finite E] (ends : E → Sym2 V), p.Prime →
    ∀ T : Fin (2 * (p - 1)) → Finset E, Pairwise (Disjoint on T) → (∀ i, (SimpleGraph.fromEdgeSet (ends '' T i)).Connected) →
      ∀ d : V → ZMod p, ∑ x, d x = Nat.card E →
        ∃ tail : E → V, (∀ e, tail e ∈ ends e) ∧ ∀ x, d x = Nat.card {e // tail e = x}

/-! ## 3. The factor 2, and other moduli -/

/-- For odd `q ≥ 3`, there are `q - 1` bases that do not suffice, in every dimension from 2 on. -/
def LowerBound : Prop :=
  ∀ q n : ℕ, Odd q → 3 ≤ q → 2 ≤ n → ¬ BasesSuffice (ZMod q) n (q - 1)

/-- For an odd prime `p`, the least possible constant in the conjecture satisfies `p ≤ c(p) ≤ 2(p - 1)`. -/
def LeastConstant : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ∃ c : ℕ, IsLeast {k | ∀ n, BasesSuffice (ZMod p) n k} c ∧ p ≤ c ∧ c ≤ 2 * (p - 1)

/-- Olson's lemma is false modulo 6. In the group ring F_p[Z_6], no power of X¹ - 1 is zero, whatever the prime `p`. -/
def OlsonFailsModuloSix : Prop :=
  ∀ p k : ℕ, p.Prime → (.single 1 1 - 1 : AddMonoidAlgebra (ZMod p) (ZMod 6)) ^ k ≠ 0

/-! ## 5. Proof of the additive basis conjecture -/

/-- **Theorem 5.1.** In a finite abelian group whose exponent divides the prime power `q`, the union of any `2(q - 1)`
generating sets is an additive basis, and it remains so when any one element is removed. -/
def UnionOfGeneratingSets : Prop :=
  ∀ (q : ℕ) (Γ : Type) [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ], IsPrimePow q → AddMonoid.exponent Γ ∣ q →
    ∀ A : Fin (2 * (q - 1)) → Multiset Γ, (∀ i, AddSubgroup.closure {g | g ∈ A i} = ⊤) →
      IsAdditiveBasis (∑ i, A i) ∧ ∀ g : Γ, IsAdditiveBasis ((∑ i, A i).erase g)

/-- The number d(K) is as the paper defines it. A finite abelian p-group is a direct sum of cyclic groups, and however it
is so written, d(K) = (q₁ - 1) + ⋯ + (qₛ - 1). -/
def DavenportWellDefined : Prop :=
  ∀ (p : ℕ) (K : Type) [AddCommGroup K] [Finite K], p.Prime → IsPGroup p (Multiplicative K) →
    (∃ (s : ℕ) (q : Fin s → ℕ), Nonempty (K ≃+ ((i : Fin s) → ZMod (q i)))) ∧
    ∀ (s : ℕ) (q : Fin s → ℕ), (K ≃+ ((i : Fin s) → ZMod (q i))) → davenport K = ∑ i, (q i - 1)

/-- **Theorem 5.2.** A multiset in a finite abelian p-group `Γ` is an additive basis if, for every proper subgroup `H`, at
least 2 d(Γ/H) - 1 of its members lie outside `H`. -/
def CriterionBySubgroups : Prop :=
  ∀ (p : ℕ) (Γ : Type) [AddCommGroup Γ] [Finite Γ], p.Prime → IsPGroup p (Multiplicative Γ) →
    ∀ B : Multiset Γ, (∀ H : AddSubgroup Γ, H ≠ ⊤ → 2 * davenport (Γ ⧸ H) - 1 ≤ outside H B) →
      IsAdditiveBasis B

/-! ## 6. Products of linear forms -/

/-- **Theorem 6.1.** Let `q` be a power of the characteristic of `F`, and let the multiset `B` of linear forms have at least
2(q - 1) codim W - 1 members outside every proper subspace `W`. Then in the product of some `(q - 1)n` members of `B`, the
coefficient of x₁^(q-1) ⋯ xₙ^(q-1) is nonzero. -/
def ProductsOfLinearForms : Prop :=
  ∀ (F : Type) [Field F] (p k q n : ℕ) [CharP F p], p.Prime → q = p ^ k →
    ∀ B : Multiset (Fin n → F),
      (∀ W : Submodule F (Fin n → F), W ≠ ⊤ → 2 * (q - 1) * codim W - 1 ≤ outside W B) →
      ∃ U ≤ B, U.card = (q - 1) * n ∧
        (U.map linearForm).prod.coeff (allExponents n (q - 1)) ≠ 0

/-- In particular, any `2(q - 1)` bases contain such a product. -/
def BasesContainFullProduct : Prop :=
  ∀ (F : Type) [Field F] (p k q n : ℕ) [CharP F p], p.Prime → q = p ^ k →
    ∀ b : Fin (2 * (q - 1)) → Basis (Fin n) F (Fin n → F),
      ∃ U ≤ pool b, U.card = (q - 1) * n ∧
        (U.map linearForm).prod.coeff (allExponents n (q - 1)) ≠ 0

/-! ## 7. Consequences -/

/-- **Corollary 7.1.** The union of any `2(q - 1)` bases of Z_q^n contains an additive basis of size at most `(q - 1)n`. -/
def SmallAdditiveBases : Prop :=
  ∀ q n : ℕ, IsPrimePow q → ∀ b : Fin (2 * (q - 1)) → Basis (Fin n) (ZMod q) (Fin n → ZMod q),
    ∃ B ≤ pool b, IsAdditiveBasis B ∧ B.card ≤ (q - 1) * n

/-- The size `(q - 1)n` cannot be reduced when all the bases are equal. -/
def SmallAdditiveBasesSharp : Prop :=
  ∀ q n k : ℕ, 2 ≤ q → ∀ b : Basis (Fin n) (ZMod q) (Fin n → ZMod q),
    ∀ B ≤ pool fun _ : Fin k => b, IsAdditiveBasis B → (q - 1) * n ≤ B.card

/-- **Corollary 7.2.** Put `2(p - 1)` invertible matrices over a field of characteristic `p` side by side, and take `p - 1`
copies of each row. Then some `(p - 1)n` distinct columns form a square matrix with nonzero permanent. -/
def NonzeroPermanent : Prop :=
  ∀ (F : Type) [Field F] (p n : ℕ) [CharP F p], p.Prime →
    ∀ M : Fin (2 * (p - 1)) → Matrix (Fin n) (Fin n) F, (∀ k, IsUnit (M k)) →
      let wide : Matrix (Fin n × Fin (p - 1)) (Fin (2 * (p - 1)) × Fin n) F := .of fun (i, _) (k, j) => M k i j
      ∃ columns : Fin n × Fin (p - 1) → Fin (2 * (p - 1)) × Fin n,
        Injective columns ∧ (wide.submatrix id columns).permanent ≠ 0

open Classical in
/-- **Corollary 7.3.** Give each vector `v i` of Z_p^n a nonempty set `L i` of allowed coefficients, and count it as
`|L i| - 1` vectors. If at least 2(p - 1) codim W - 1 then lie outside every proper subspace `W`, every vector is a
combination with allowed coefficients. -/
def CoefficientSets : Prop :=
  ∀ (p n k : ℕ) [Fact p.Prime] (v : Fin k → Fin n → ZMod p) (L : Fin k → Finset (ZMod p)), (∀ i, (L i).Nonempty) →
    (∀ W : Submodule (ZMod p) (Fin n → ZMod p), W ≠ ⊤ →
      2 * (p - 1) * codim W - 1 ≤ ∑ i with v i ∉ W, ((L i).card - 1)) →
    ∀ w : Fin n → ZMod p, ∃ c : Fin k → ZMod p, (∀ i, c i ∈ L i) ∧ ∑ i, c i • v i = w

/-- With sets of `s ≥ 2` allowed coefficients, any `k ≥ 2(p - 1)/(s - 1)` bases suffice. -/
def BasesWithCoefficientSets : Prop :=
  ∀ p n k s : ℕ, p.Prime → 2 * (p - 1) ≤ k * (s - 1) →
    ∀ (b : Fin k → Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (L : Fin k → Fin n → Finset (ZMod p)),
      (∀ i j, s ≤ (L i j).card) →
      ∀ w : Fin n → ZMod p, ∃ c : Fin k → Fin n → ZMod p, (∀ i j, c i j ∈ L i j) ∧ ∑ i, ∑ j, c i j • b i j = w

/-- For `p ≥ 5`, every vector is a combination of any three bases in which no coefficient is zero. -/
def ThreeBasesNowhereZero : Prop :=
  ∀ p n : ℕ, p.Prime → 5 ≤ p → ∀ b : Fin 3 → Basis (Fin n) (ZMod p) (Fin n → ZMod p),
    ∀ w : Fin n → ZMod p, ∃ c : Fin 3 → Fin n → ZMod p, (∀ i j, c i j ≠ 0) ∧ ∑ i, ∑ j, c i j • b i j = w

/-- **Zero-sum cycles:** N(p, n) = O(pn). Every labeling by Z_p^n of the complete directed graph on at least `10pn` vertices
has a directed cycle with sum zero. -/
def ZeroSumCycles : Prop :=
  ∀ p n N : ℕ, p.Prime → 1 ≤ n → 10 * p * n ≤ N → ∀ w : Fin N → Fin N → Fin n → ZMod p, HasZeroSumCycle w

end AdditiveBases
