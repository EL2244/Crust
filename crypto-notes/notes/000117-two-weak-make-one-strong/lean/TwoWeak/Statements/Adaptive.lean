import TwoWeak.Definitions.Statistical
import Shared.Algebra.Representations.Defs
import Shared.Quantum.Definitions.Degree

/-!
# Part I: from non-adaptive to adaptive security
-/

noncomputable section
namespace TwoWeak
open Equiv Filter Matrix MeasureTheory Shared.Quantum Topology

/-! ## Two weak make one strong -/

/-- **Theorem 1.1(a).** If two independent random permutations are `ε`-secure against `Q` non-adaptive forward queries in
place, then their cascade is `9 Q √ε`-secure against `Q` adaptive in-place queries in both directions. -/
def TwoWeakPermutations : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (μ₁ μ₂ : Law (Perm V)) (Q : ℕ) (ε : ℝ),
    SecureNonAdaptively inPlaceOracle Q ε μ₁ → SecureNonAdaptively inPlaceOracle Q ε μ₂ →
    Secure (fun π => withInverse (inPlaceOracle π)) Q (9 * Q * √ε) (cascade μ₁ μ₂)

/-- **Theorem 1.1(b).** The same for the XOR of two random functions, with standard queries. -/
def TwoWeakFunctions : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) (μ₁ μ₂ : Law (V → Block ℓ)) (Q : ℕ) (ε : ℝ),
    SecureNonAdaptively standardOracle Q ε μ₁ → SecureNonAdaptively standardOracle Q ε μ₂ →
    Secure standardOracle Q (9 * Q * √ε) ((μ₁.prod μ₂).map fun f => f.1 + f.2)

/-- **Theorem 1.1(c).** The same for two random unitaries that resist non-adaptive queries to `1 ⊕ U ⊕ Ū`. In each adaptive
query, a control register chooses among the identity, `U`, `U†`, `Ū` and `Uᵀ`. -/
def TwoWeakUnitaries : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (μ₁ μ₂ : Measure (unitaryGroup V ℂ)) (Q : ℕ) (ε : ℝ),
    IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
    Compact.SecureNonAdaptively (fun U => withConjugate U.1) Q ε μ₁ →
    Compact.SecureNonAdaptively (fun U => withConjugate U.1) Q ε μ₂ →
    Compact.Secure (fun U => controlled ![1, U.1, U.1ᴴ, U.1.map star, U.1ᵀ]) Q (9 * Q * √ε)
      (μ₁.prod μ₂) fun (U₁, U₂) => U₁⁻¹ * U₂

/-- **Theorem 4.2.** The theorem for a continuous unitary representation `ρ` of any compact group. -/
def TwoWeakInCompactGroups : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype X] [DecidableEq X] (ρ : UnitaryRep G X) (μ₁ μ₂ : Measure G) (Q : ℕ) (ε₁ ε₂ : ℝ),
    Continuous ρ → IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
    Compact.SecureNonAdaptively (fun g => withConjugate (ρ g)) Q ε₁ μ₁ →
    Compact.SecureNonAdaptively (fun g => withConjugate (ρ g)) Q ε₂ μ₂ →
    Compact.Secure (fun g => withInverse (withConjugate (ρ g))) Q ((2 * Q + 1) * (√(2 * ε₁) + √(2 * ε₂)))
      (μ₁.prod μ₂) fun (g₁, g₂) => g₁⁻¹ * g₂

/-- **Corollary 4.6.** With `m` copies in place of each factor, the advantage falls exponentially in `m` if `ε < 1/2`. -/
def ManyWeakFactors : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype X] [DecidableEq X] (ρ : UnitaryRep G X) (μ : Measure G) (Q m : ℕ) (ε : ℝ),
    Continuous ρ → IsProbabilityMeasure μ →
    Compact.SecureNonAdaptively (fun g => withConjugate (ρ g)) Q ε μ →
    let copies := Measure.pi fun _ : Fin m => μ
    Compact.Secure (fun g => withInverse (withConjugate (ρ g))) Q ((4 * Q + 2) * √(2 * ε) ^ m)
      (copies.prod copies) fun (g, h) => (List.ofFn g).prod⁻¹ * (List.ofFn h).prod

/-- **Section 3.** The same for permutations, with the queries of Theorem 1.1(a). -/
def ManyWeakPermutations : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (μ : Law (Perm V)) (Q m : ℕ) (ε : ℝ), SecureNonAdaptively inPlaceOracle Q ε μ →
    Secure (fun π => withInverse (inPlaceOracle π)) Q ((4 * Q + 2) * √(2 * ε) ^ m) (cascade (power μ m) (power μ m))

/-- **Section 3.** The cascade of Theorem 1.1(a) also resists `⌊Q/2⌋` standard queries in both directions. -/
def CascadeResistsStandardQueries : Prop :=
  ∀ (n : ℕ) (μ₁ μ₂ : Law (Perm (Block n))) (Q : ℕ) (ε : ℝ),
    SecureNonAdaptively inPlaceOracle Q ε μ₁ → SecureNonAdaptively inPlaceOracle Q ε μ₂ →
    Secure (fun π => standardOracle (bothWays π)) (Q / 2) (9 * Q * √ε) (cascade μ₁ μ₂)

/-! ## Non-adaptivity is a symmetry -/

/-- **Section 2.2.** The state after `Q` queries of any kind is equivariant exactly if it can be made with `Q` non-adaptive
forward queries in place. A kind of query is an oracle `O` of degree one in the table of the permutation. That covers in-place
and standard queries, in either direction, and any choice among them (see `Sanity`). -/
def NonAdaptivityIsASymmetry : Prop :=
  ∀ (V X : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype X] [DecidableEq X] (O : Perm V → Op X)
    (D : QueryAlgorithm X Bool) (Q : ℕ), DegreeIn (fun π : Perm V => ⇑π) 1 O →
    (Equivariant (fun π => D.state (O π) Q) ↔ MadeNonAdaptively inPlaceOracle Q fun π => D.state (O π) Q)

/-- **Section 2.2.** An attacker who feeds an answer back in, and so holds `π 0` and `π (π 0)`, fails this test of
non-adaptivity. -/
def FeedbackFailsTheTest : Prop := ∀ n, 2 ≤ n → ¬ Equivariant fun π : Perm (Block n) => ket (π 0, π (π 0))

/-- **Section 2.3.** An adaptive attacker on the cascade `π₁⁻¹ π₂` passes the test, if `π₂` is uniform and is stored in
superposition beside her state. So as far as `π₁` is concerned, she is non-adaptive. -/
def AttacksOnTheCascadePassTheTest : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : QueryAlgorithm (V ⊕ V) Bool) (Q : ℕ),
    let φ (π₁ : Perm V) : Ket (Perm V × (V ⊕ V) × D.Work) :=
      fun (π₂, z) => uniformKet (Perm V) π₂ * D.state (withInverse (inPlaceOracle (π₁⁻¹ * π₂))) Q z
    Equivariant φ ∧ MadeNonAdaptively inPlaceOracle Q φ

/-! ## Counterexamples -/

/-- The cipher `x ↦ k + x`, with a uniform key `k`. -/
def oneTimePad (n : ℕ) : Law (Perm (Block n)) := law fun k : Block n => Equiv.addLeft k

/-- **Section 3.** This cipher is perfectly secure against one classical query, but one quantum query in place detects a
cascade of two copies. -/
def ClassicalSecurityIsNotEnough : Prop :=
  ∀ n, 1 ≤ n → (∀ x, ((oneTimePad n).map fun π => π x) = (unif (Perm (Block n))).map fun π => π x) ∧
    Distinguishable inPlaceOracle 1 (1 - 1 / (2 ^ n - 1)) (cascade (oneTimePad n) (oneTimePad n))

/-- A uniform permutation, conditioned on swapping `0` with some other block. -/
def swapsZero (n : ℕ) : Law (Perm (Block n)) := (unif (Perm (Block n))).cond fun π => π 0 ≠ 0 ∧ π (π 0) = 0

/-- **Section 5.1.** This permutation is `O(√(Q/N))`-secure against `Q` non-adaptive queries of either type, but two adaptive
queries detect it. -/
def OneFactorIsNotEnough : Prop :=
  ∃ C : ℝ, ∀ n Q : ℕ, 1 ≤ n →
    SecureNonAdaptively inPlaceOracle Q (C * √(Q / 2 ^ n)) (swapsZero n) ∧
    SecureNonAdaptively forwardOracle Q (C * √(Q / 2 ^ n)) (swapsZero n) ∧
    Distinguishable inPlaceOracle 2 (1 - 2 / 2 ^ n) (swapsZero n) ∧
    Distinguishable forwardOracle 2 (1 - 2 / 2 ^ n) (swapsZero n)

/-- **Proposition 5.1.** On `n = 4t` bits, some random permutation is `O(Q³/N^(1/4))`-secure against `Q` non-adaptive standard
queries, for every `Q`, but `t + 1` standard queries have advantage `1 - o(1)` against the cascade of two copies. -/
def StandardQueriesAreNotEnough : Prop :=
  ∃ (C : ℝ) (β : ℕ → ℝ), Tendsto β atTop (𝓝 1) ∧ ∀ t : ℕ, ∃ μ : Law (Perm (Block (4 * t))),
    (∀ Q : ℕ, SecureNonAdaptively forwardOracle Q (C * Q ^ 3 / 2 ^ t) μ) ∧
    Distinguishable forwardOracle (t + 1) (β t) (cascade μ μ)

/-- **The end of Section 5.** Theorem 1.1(a) is false if its hypothesis is stated with standard queries. -/
def InPlaceQueriesAreNeeded : Prop :=
  ¬ ∀ (n : ℕ) (μ : Law (Perm (Block n))) (Q : ℕ) (ε : ℝ), SecureNonAdaptively forwardOracle Q ε μ →
    Secure (fun π => withInverse (inPlaceOracle π)) Q (9 * Q * √ε) (cascade μ μ)

end TwoWeak
