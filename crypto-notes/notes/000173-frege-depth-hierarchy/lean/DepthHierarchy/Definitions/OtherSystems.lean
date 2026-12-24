import DepthHierarchy.Definitions.SequentCalculus
import Shared.Complexity.Definitions.DecisionTree
import Shared.ProofSystems.FregeDepth
import Shared.ProofSystems.FregeComplete
/-!
# Res(k), and Frege systems with a limit on depth

These are used only in Corollary 15.5 and Theorem 16.1.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {V : Type}

namespace Res

/-- Resolution over DNFs. A line is a list of terms, and a term is a list of literals. The rule `and` covers both the
introduction and the elimination of a conjunction. -/
inductive Infers (τ : CNF V) : List (DNF V) → DNF V → Prop
  | clause {C} : C ∈ τ → Infers τ [] (C.map fun l => [l])
  | excludedMiddle (y : V) : Infers τ [] [[(y, true)], [(y, false)]]
  | weaken {F G} : F ⊆ G → Infers τ [F] G
  | and {s t u} (F) : u ⊆ s ++ t → Infers τ [s :: F, t :: F] (u :: F)
  | cut (t F) : Infers τ [t :: F, (t.map fun l => [negate l]) ++ F] F

/-- A derivation of the empty line from `τ`, in which all lines are `k`-DNFs. -/
structure Refutation (k : ℕ) (τ : CNF V) (lines : List (DNF V)) : Prop where
  derivation : Derivation (Infers τ) lines
  empty : [] ∈ lines
  width : ∀ F ∈ lines, F.WidthAtMost k

/-- The number of lines, terms and literals together. -/
def size (lines : List (DNF V)) : ℕ := (lines.map fun F => (F.map fun t => t.length + 1).sum + 1).sum

end Res

/-- The connectives 0, ¬ and ∨. -/
def fregeBasis : List Frege.Connective := [.const false, .not, .or]

/-- A refutation by the rules `F` whose lines are written with 0, ¬ and ∨ and have depth at most `d`. A run of ∨s counts
once, and a negation ends it. -/
structure FregeRefutation (F : Frege.System) (d : ℕ) (τ : CNF V) (lines : List (Frege.Formula V)) : Prop where
  refutation : F.Refutation τ lines
  basis : ∀ A ∈ lines, A.Over fregeBasis
  depth : ∀ A ∈ lines, A.depth ≤ d

end DepthHierarchy
