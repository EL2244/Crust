/-!
# Derivations

A proof system is given by a type `Line` and a relation `Infers premises conclusion`. An axiom is inferred from no
premises.
-/
namespace ProofSystems
variable {Line : Type}

/-- A list of lines, newest first, each of which is inferred from earlier ones. A line may serve as a premise any number
of times, so derivations are dag-like. -/
inductive Derivation (Infers : List Line → Line → Prop) : List Line → Prop
  | nil : Derivation Infers []
  | cons {earlier premises line} : Derivation Infers earlier → Infers premises line → premises ⊆ earlier →
      Derivation Infers (line :: earlier)

/-- The premises can be chosen so that every path from lines to their premises has at most `h` edges. -/
def HeightAtMost (Infers : List Line → Line → Prop) (lines : List Line) (h : Nat) : Prop :=
  ∃ level : Line → Nat, ∀ line ∈ lines, level line ≤ h ∧
    ∃ premises, Infers premises line ∧ ∀ p ∈ premises, p ∈ lines ∧ level p < level line

end ProofSystems
