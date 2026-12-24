import HypercubeSlicing.Definitions

/-! # What is proved -/

namespace HypercubeSlicing

open Finset Real Filter Topology Complexity

/-! ## Slicing (Section 1) -/

/-- **Theorem 1.1(a).** For any `m` hyperplanes, in any dimension, some vertex is incident to at most
`49 m ⌈log (64 m)⌉` sliced edges. -/
def VertexOnFewSlicedEdges : Prop :=
  ∀ (n m : ℕ) (ℓ : Fin m → Hyperplane (Fin n)), ∃ x, slicedEdgesAt ℓ x ≤ 49 * m * ⌈logb 2 (64 * m)⌉₊

/-- **Theorem 1.1(b).** If `m` hyperplanes slice every edge of `{0,1}ⁿ`, then `m ≥ n / (49 ⌈log n⌉)`. -/
def ManyHyperplanesNeeded : Prop :=
  ∀ (n m : ℕ) (ℓ : Fin m → Hyperplane (Fin n)), 3 ≤ n → SlicesEveryEdge ℓ → (n : ℝ) / (49 * ⌈logb 2 n⌉₊) ≤ m

/-- **Theorem 1.1(a) again, in Mathlib's terms alone.** A hyperplane is an affine subspace of dimension `n - 1`, an edge is
a pair of points of `{0,1}ⁿ` that differ in exactly one coordinate, and `SOppSide` means "strictly on opposite sides". -/
def VertexOnFewAffinelySlicedEdges : Prop :=
  ∀ (n m : ℕ) (H : Fin m → AffineSubspace ℝ (Fin n → ℝ)), (∀ g, Module.finrank ℝ (H g).direction + 1 = n) →
    ∃ u : Fin n → ℝ, Set.range u ⊆ {0, 1} ∧
      {v | Set.range v ⊆ {0, 1} ∧ hammingDist u v = 1 ∧ ∃ g, (H g).SOppSide u v}.encard ≤ 49 * m * ⌈logb 2 (64 * m)⌉₊

/-- **Theorem 1.1(b) again,** in the same terms. -/
def ManyAffineHyperplanesNeeded : Prop :=
  ∀ (n m : ℕ) (H : Fin m → AffineSubspace ℝ (Fin n → ℝ)), 3 ≤ n → (∀ g, Module.finrank ℝ (H g).direction = n - 1) →
    (∀ u v : Fin n → ℝ, Set.range u ⊆ {0, 1} → Set.range v ⊆ {0, 1} → hammingDist u v = 1 → ∃ g, (H g).SOppSide u v) →
    (n : ℝ) / (49 * ⌈logb 2 n⌉₊) ≤ m

/-- Part (a) is optimal up to its logarithm: for `m ≤ n`, some `m` hyperplanes slice `m` edges at every vertex. -/
def EveryVertexOnManySlicedEdges : Prop :=
  ∀ n m : ℕ, m ≤ n → ∃ ℓ : Fin m → Hyperplane (Fin n), ∀ x, slicedEdgesAt ℓ x = m

/-- So is part (b): the slicing number lies between that bound and Paterson's `⌈5n/6⌉`. -/
def SlicingNumberBounds : Prop :=
  ∀ n : ℕ, 3 ≤ n → (n : ℝ) / (49 * ⌈logb 2 n⌉₊) ≤ slicingNumber n ∧ slicingNumber n ≤ ⌈(5 * n / 6 : ℝ)⌉₊

/-- **The exponent is 1:** the slicing number is `n ^ (1 + o(1))`. -/
def ExponentIsOne : Prop := Tendsto (fun n : ℕ => logb n (slicingNumber n)) atTop (𝓝 1)

/-! ## Parity in depth two (Section 4) -/

open Classical in
/-- **Corollary 4.1.** Let `f₁, …, fₘ` be threshold functions, and let parity, or its negation, be a threshold function
`top` of `(x₁, …, xₙ, f₁(x), …, fₘ(x))`. Then at least `(n - 1) / (98 ⌈log n⌉)` of the `f_g` depend on any given bit. -/
def EveryBitFeedsManyGates : Prop :=
  ∀ (n m : ℕ) (f : Fin m → Vertex (Fin n) → Bool) (top : Vertex (Fin n ⊕ Fin m) → Bool) (negated : Bool),
    4 ≤ n → (∀ g, IsThreshold (f g)) → IsThreshold top →
    (∀ x, top (Sum.elim x fun g => f g x) = (negated ^^ parityOf x)) →
    ∀ i, (n - 1 : ℝ) / (98 * ⌈logb 2 n⌉₊) ≤ #{g | DependsOnBit (f g) i}

/-- **Parity needs `Ω(n / log n)` gates and `Ω(n² / log n)` wires** in a threshold circuit of depth two with arbitrary
real weights. -/
def ParityNeedsManyGatesAndWires : Prop :=
  ∀ (n : ℕ) (C : Circuit (Fin n) Unit), 4 ≤ n → IsDepthTwoParityCircuit C →
    (n - 1 : ℝ) / (98 * ⌈logb 2 n⌉₊) ≤ C.size ∧ n * (n - 1 : ℝ) / (98 * ⌈logb 2 n⌉₊) ≤ C.wires

/-- Both bounds are optimal up to their logarithm: the usual circuit has `n + 1` gates and `n² + n` wires. -/
def UsualParityCircuit : Prop :=
  ∀ n : ℕ, ∃ C : Circuit (Fin n) Unit, IsDepthTwoParityCircuit C ∧ C.size = n + 1 ∧ C.wires = n ^ 2 + n

/-! ## What the method gives, and why it loses a logarithm (Sections 3 and 5) -/

/-- Any distribution of exponents with the two properties (3.2) finds a vertex whose number of sliced edges is at most
49 times the expected degree. This is what the proof in Section 3 shows, though it is printed for one distribution. -/
def AdmissibleExponentsFindVertex : Prop :=
  ∀ (n m : ℕ) (ℓ : Fin m → Hyperplane (Fin n)) (ν : Law (Fin m → ℕ)), Admissible ν →
    ∃ x, slicedEdgesAt ℓ x ≤ 49 * expectedDegree ν

/-- Coin tosses give such a distribution, with expected degree at most `m ⌈log (64 m)⌉`. -/
def AdmissibleExponentsExist : Prop :=
  ∀ m : ℕ, ∃ ν : Law (Fin m → ℕ), Admissible ν ∧ expectedDegree ν ≤ m * ⌈logb 2 (64 * m)⌉₊

/-- **Section 5.** The two properties force the expected degree to be `Ω(m log m)`, even if the exponents are
dependent. -/
def AdmissibleExponentsAreLarge : Prop :=
  ∀ (m : ℕ) (ν : Law (Fin m → ℕ)), Admissible ν → 61 / 64 * m * logb 2 m ≤ expectedDegree ν

end HypercubeSlicing
