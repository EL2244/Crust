import QuantumEntropy.Definitions
import Shared.Probability.Entropy.Definitions

/-!
# What is proved

None of these statements has an unproved hypothesis. The proofs are collected in `QuantumEntropy.Main`.
-/

namespace QuantumEntropy
open Finset

/-! ## The inequality -/

/-- **The theorem of Lieb and Ruskai.** Every state obeys the basic inequalities. -/
def StatesAreBasic : Prop := ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : State α), Basic ρ.entropy

/-- **Theorem 1.1, the inequality.** Every state of the 28 systems, in any finite dimensions, satisfies
ZY(a₁, b₁, c₁, d₁) + 10⁵ Δ ≥ 0. -/
def InequalityHolds : Prop := ∀ ρ : State System, 0 ≤ penalizedZY (10 ^ 5) ρ.entropy

/-- **Theorem 1.1, the basic inequalities do not imply it.** One table obeys them and violates the inequality, whatever constant
stands in the place of 10⁵. -/
def InequalityIsIndependent : Prop := ∃ S : Finset System → ℝ, Basic S ∧ ∀ C, penalizedZY C S = -1

/-- **The answer to Pippenger's question is no.** For 28 or more systems, some linear inequality holds for the entropies of
all states and does not follow from the basic inequalities. -/
def BasicInequalitiesAreIncomplete : Prop := ∀ n ≥ 28, ∃ L : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ,
  (∀ ρ : State (Fin n), 0 ≤ L ρ.entropy) ∧ ¬ ∀ S, Basic S → 0 ≤ L S

/-- **Corollary 1.2.** For 28 or more systems, the quantum entropy cone is strictly smaller than the basic cone. -/
def ConesDiffer : Prop := ∀ n ≥ 28, quantumCone n ⊂ basicCone n

/-- **Theorem 7.1.** Whatever the sizes of the four families, some table obeys the basic inequalities and has ZY = −1 and Δ = 0. -/
def ViolationWithoutPenalty : Prop := ∀ (n : Label → ℕ) [∀ v, NeZero (n v)], ∃ S : Finset (Families n) → ℝ,
  Basic S ∧ ZY S ⟨.a, 0⟩ ⟨.b, 0⟩ ⟨.c, 0⟩ ⟨.d, 0⟩ = -1 ∧ penalty S = 0

/-- **Lemma 7.2.** With at least four systems in each family, the penalty of a state is nonnegative, and at least each of its
terms. -/
def PenaltyDominates : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (n : V → ℕ), (∀ v, 4 ≤ n v) →
  ∀ ρ : State (Families n), 0 ≤ penalty ρ.entropy ∧ CopiesUpTo ρ.entropy (penalty ρ.entropy)

/-! ## The second sample -/

/-- **Theorem 2.2, the approximate copy lemma.** Split `q ≥ 3` labels into `A` and `B`. Let `ρ` have `2s` systems of each label,
where `s = 2^(q−1) + 1`, and let them be copies up to `ε`. Then some state `ω` has the entropies of `N` repetitions of the
originals together with a second sample of `A`, up to an error for each repetition that is linear in `ε` and independent of the
dimensions. (The paper writes λ for `err`. The systems v′ with v in `B` play no part.) -/
def ApproximateCopyLemma : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : Finset V) (q s : ℕ),
    A = Bᶜ → q = Fintype.card V → 3 ≤ q → s = 2 ^ (q - 1) + 1 →
  ∀ (ρ : State (Families fun _ : V => 2 * s)) (ε err : ℝ), CopiesUpTo ρ.entropy ε → q * (16 * s + 33) * ε < err →
  ∃ (N : ℕ) (ω : State (V ⊕ V)), 1 ≤ N ∧
    -- The first sample has nearly the right entropies,
    (∀ X ⊆ A, ∀ Y ⊆ B, |ω.entropy (unprimed X ∪ unprimed Y) / N - ρ.entropy (originals (X ∪ Y))| ≤ err) ∧
    -- so does the second,
    (∀ X ⊆ A, ∀ Y ⊆ B,
      |ω.entropy (primed X ∪ unprimed Y) / N - ρ.entropy (originals (X ∪ Y))| ≤ (4 * Y.card + 1) * err) ∧
    -- and the two are nearly independent given B.
    condInfo ω.entropy (unprimed A) (primed A) (unprimed B) / N ≤ (4 * B.card + 4) * err

/-! ## Pippenger's theorems

The paper quotes these. They also test the definitions: the second would fail if `Basic` left out one of its inequalities, or if
there were no entangled states. -/

/-- **The quantum entropy cone is a convex cone.** -/
def QuantumConeIsConvexCone : Prop := ∀ n, ∃ C : ConvexCone ℝ (Finset (Fin n) → ℝ), quantumCone n = C

/-- **The two cones agree for at most three systems.** So the least number for which they differ lies between 4 and 28. -/
def ConesAgree : Prop := ∀ n ≤ 3, quantumCone n = basicCone n

/-! ## Classical states and entangled states -/

/-- **Classical copies have no penalty.** If a state is diagonal, and systems with the same label take the same value in every
outcome of positive probability, then Δ = 0. -/
def ClassicalCopiesHaveNoPenalty : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : V → ℕ) (ρ : State (Families n)), ρ.matrix.IsDiag →
    (∀ z, ρ.matrix z z ≠ 0 → ∀ v i j, (z ⟨v, i⟩).val = (z ⟨v, j⟩).val) → penalty ρ.entropy = 0

/-- **Random variables have perfect spares.** For any random variables `x v`, some state has no penalty and has their Shannon
entropies as its entropies. In the proof each family shares one classical value. (A `Law` is a distribution of finite support, and
the variables take their values in one finite alphabet `T`.) -/
def SharedClassicalValues : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : V → ℕ) (Ω T : Type) [Fintype T] (μ : Law Ω) (x : V → Ω → T),
  ∃ ρ : State (Families n), penalty ρ.entropy = 0 ∧ ∀ J, ρ.entropy J = (μ.map fun ω (v : J.image Sigma.fst) => x v ω).entropy

/-- **The theorem of Zhang and Yeung** for the Shannon entropy of four random variables. We derive it as the case of
`InequalityHolds` for those states. -/
def ClassicalZhangYeung : Prop := ∀ (Ω T : Type) [Fintype T] (μ : Law Ω) (a b c d : Ω → T),
  μ.mutualInfo c d ≤ μ.mutualInfo a b + 2 * μ.condMutualInfo c d a + μ.condMutualInfo c d b
    + μ.condMutualInfo a c d + μ.condMutualInfo a d c

/-- **Without spares there is no copy lemma** (Section 2.2). Some state of two systems has S(B|A) = −1, and no state of three
has both S(B|A) < 0 and S(B|A′) < 0. Here B, A and A′ are the systems 0, 1 and 2. -/
def NoSecondSampleOfEntanglement : Prop :=
  (∃ ρ : State (Fin 2), condEntropy ρ.entropy {0} {1} = -1) ∧
    ¬ ∃ ω : State (Fin 3), condEntropy ω.entropy {0} {1} < 0 ∧ condEntropy ω.entropy {0} {2} < 0

end QuantumEntropy
