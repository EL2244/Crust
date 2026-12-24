import OTCombiners.Definitions.RandomOracle
/-! # What is proved -/
namespace OTCombiners

/-! ## Impossibility -/

/-- **Theorem 1.1.** If `2k ≤ m`, then there is no fully black-box `k`-out-of-`m` combiner for oblivious transfer. -/
def NoCombinerWithoutMajority : Prop := ∀ k m : ℕ, 0 < k → 2 * k ≤ m → ¬ CombinerExists (allBut k m) (allBut k m)

/-- Some set of Alice's and some set of Bob's together contain all the candidates. -/
def Cover {m : ℕ} (𝒜 ℬ : Set (Finset (Fin m))) : Prop := ∃ S ∈ 𝒜, ∃ S' ∈ ℬ, S ∪ S' = Finset.univ

/-- The shape of the candidates that cannot be combined: a request from Bob and a reply from Alice. -/
@[reducible] def twoMessages : Shape where
  tape κ := κ
  messages _ := 2
  length κ := 3 * κ + 6

/-- **Theorem 7.1.** If the candidates can be divided between Alice and Bob, then there is no combiner, even for
candidates that have two messages and never make an error. (For `m = 0` this is vacuous, since an oracle algorithm must
name a question. Protocols that call nothing are covered by `m = 1`.) -/
def NoCombinerIfCovered : Prop := ∀ (m : ℕ) (𝒜 ℬ : Set (Finset (Fin m))),
  IsAdversaryStructure 𝒜 → IsAdversaryStructure ℬ → Cover 𝒜 ℬ → ¬ ∃ C, IsCombiner 𝒜 ℬ twoMessages C

/-- **Remark 7.2.** A random oracle does not help, even if the reduction may program it. -/
def NoCombinerWithRandomOracle : Prop := ∀ (m : ℕ) (𝒜 ℬ : Set (Finset (Fin m))),
  IsAdversaryStructure 𝒜 → IsAdversaryStructure ℬ → Cover 𝒜 ℬ → ¬ ∃ C, IsHashCombiner 𝒜 ℬ twoMessages C

/-! ## What can be combined -/

/-- **Theorem 7.1 and Proposition 7.4.** A combiner exists if and only if the candidates cannot be divided. -/
def WhichCombinersExist : Prop := ∀ (m : ℕ) (𝒜 ℬ : Set (Finset (Fin m))),
  IsAdversaryStructure 𝒜 → IsAdversaryStructure ℬ → (CombinerExists 𝒜 ℬ ↔ ¬ Cover 𝒜 ℬ)

/-- A secure majority is enough. -/
def MajoritySuffices : Prop := ∀ k m : ℕ, k ≤ m → m < 2 * k → CombinerExists (allBut k m) (allBut k m)

/-- **Proposition 7.4.** The reductions can be uniform and fixed in advance, and the adversary may toss coins. -/
def UniformReductionsSuffice : Prop := ∀ (m : ℕ) (𝒜 ℬ : Set (Finset (Fin m))),
  IsAdversaryStructure 𝒜 → IsAdversaryStructure ℬ → ¬ Cover 𝒜 ℬ →
    ∀ s : Shape, s.IsPolyTime → ∃ C ℛ, IsUniformCombiner 𝒜 ℬ s C ℛ

/-- **Section 3: candidates that can only half fail.** Two candidates can be combined if there is a role in which no
function at all breaks the first. Any attack on the combined protocol gives one on the first candidate, and, if there is
such a role, one on the second. -/
def OneUnconditionalGuaranteeSuffices : Prop := ∀ s : Shape, s.IsPolyTime →
  ∃ (C : Construction (Call 2)) (ℛ : Set (UniformReduction (Call 2 ⊕ View))), C.IsPolyTime ∧ ℛ.Finite ∧
    ∀ candidates : Fin 2 → OT s, (∀ j, (candidates j).IsCorrect) →
      ∀ q Z, (C.run (call candidates)).BrokenOnAverage q Z → 0 ∈ brokenBy ℛ candidates Z ∧
        ((∃ p, ∀ Z', ¬ (candidates 0).BrokenBy p Z') → 1 ∈ brokenBy ℛ candidates Z)

/-- **Section 3: no fully black-box construction adds such a guarantee to an arbitrary OT.** It cannot be that no
function breaks the new protocol in the role `p`, while every attack in the other role gives one on the old protocol. -/
def NoUnconditionalGuaranteeCanBeAdded : Prop := ∀ p : Party,
  ¬ ∃ C : Construction (Call 1), C.IsPolyTime ∧
    ∀ old : Fin 1 → OT twoMessages, (∀ j, (old j).IsCorrect) →
      ∀ q Z, (C.run (call old)).BrokenBy q Z → q ≠ p ∧ broken old Z = Finset.univ

end OTCombiners
