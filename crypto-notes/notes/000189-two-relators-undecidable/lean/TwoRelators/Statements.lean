import Shared.Complexity.Definitions.WordProblem
import TwoRelators.Definitions.Presentations
import TwoRelators.Definitions.Complexes

/-!
# Two relators are enough for undecidability

These are the results of the paper's introduction. Algorithms are Mathlib's computable and partial recursive functions. The
one definition that comes from the shared library is `wordProblem R`, the set of words that are trivial in `Presented R`.
-/

namespace TwoRelators

open Complexity (wordProblem)

/-- **Theorem 1.1.** Every finitely presented group embeds in a group with two generators and two relators. -/
def EmbeddingTheorem : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G], ∃ r s : Word 2, Embeds G (Presented [r, s])

/-- **Theorem 1.1, second sentence.** Some group with two generators and two relators has an unsolvable word problem. -/
def UnsolvableWordProblem : Prop :=
  ∃ r s : Word 2, ¬ComputablePred (· ∈ wordProblem [r, s])

/-- The least number of relators of a group with an unsolvable word problem is two. That one is not enough is Magnus's
theorem. -/
def MinimumIsTwo : Prop :=
  IsLeast {m | ∃ (k : ℕ) (R : List (Word k)), R.length = m ∧ ¬ComputablePred (· ∈ wordProblem R)} 2

/-- A single group with two generators and two relators contains every finitely presented group. -/
def UniversalGroup : Prop :=
  ∃ r s : Word 2, ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G], Embeds G (Presented [r, s])

/-- **Theorem 1.2.** Given a finite presentation of a group `Q` and a word `w`, an algorithm outputs `n > 0` and `W` such
that `⟨p, t ∣ p⁻² tⁿ p² = tⁿ⁺¹, (p W(t, p²))³ = p²⟩` is trivial if `w = 1` in `Q`, and is infinite and perfect otherwise. -/
def BalancedPresentations : Prop :=
  ∃ algorithm : ℕ × List (List (ℕ × Bool)) × List (ℕ × Bool) → ℕ × Word 2, Computable algorithm ∧
    ∀ k (R : List (Word k)) (w : Word k) n W, algorithm (k, R.map Word.numbered, w.numbered) = (n, W) →
      0 < n ∧
      (w ∈ wordProblem R → Subsingleton (BalancedGroup n W)) ∧
      (w ∉ wordProblem R → Infinite (BalancedGroup n W) ∧ Group.IsPerfect (BalancedGroup n W))

/-- **Corollary 1.3.** For each `k ≥ 2`, no algorithm decides whether a presentation with `k` generators and `k` relators
defines the trivial group. -/
def TrivialityIsUndecidable : Prop :=
  ∀ k ≥ 2, ¬ComputablePred fun R : Fin k → Word k => Subsingleton (Presented (List.ofFn R))

/-- **Corollary 1.3, second sentence.** No algorithm, given the faces of a finite simplicial complex of dimension two,
decides whether it is contractible. This holds even if the algorithm has to halt and be right only for acyclic complexes. -/
def ContractibilityIsUndecidable : Prop :=
  ¬∃ algorithm : Finset (Finset ℕ) →. Bool, Partrec algorithm ∧
    ∀ K : FiniteComplex, K.HasDimension 2 → K.IsAcyclic →
      ∃ answer ∈ algorithm K.finite.toFinset, (answer = true ↔ ContractibleSpace K.realization)

end TwoRelators
