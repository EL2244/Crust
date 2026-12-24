import Mathlib
import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# The sequent calculus, with a limit on depth

This is the one-sided (Tait-style) calculus LK of Section 11.1, with gates of unbounded fan-in. A `Derivation` is dag-like: a
line may be used as a premise any number of times. Lists stand for the paper's finite sets.
-/
namespace DepthHierarchy
open ProofSystems
variable {V : Type}

/-- The negation of a literal. -/
def negate (l : Literal V) : Literal V := (l.1, !l.2)

namespace LK

inductive Formula (V : Type)
  | lit (l : Literal V)
  | or (Θ : List (Formula V))
  | and (Θ : List (Formula V))

/-- Negation, by De Morgan's laws. -/
def Formula.neg : Formula V → Formula V
  | .lit l => .lit (negate l)
  | .or Θ => .and (Θ.map neg)
  | .and Θ => .or (Θ.map neg)

/-- The number of occurrences of literals and gates. -/
def Formula.size : Formula V → ℕ
  | .lit _ => 1
  | .or Θ | .and Θ => (Θ.map size).sum + 1

/-- The formulas of `LK_d` have at most `d` levels of gates. So `LK_0` is resolution. -/
inductive Depth : ℕ → Formula V → Prop
  | lit {d} (l) : Depth d (.lit l)
  | or {d Θ} : (∀ θ ∈ Θ, Depth d θ) → Depth (d + 1) (.or Θ)
  | and {d Θ} : (∀ θ ∈ Θ, Depth d θ) → Depth (d + 1) (.and Θ)

/-- The formulas of `LK_{d,k}` have at most `d` levels of gates above a bottom level whose gates have at most `k` inputs. -/
inductive DepthFanIn : (d k : ℕ) → Formula V → Prop
  | lit {d k} (l) : DepthFanIn d k (.lit l)
  | bottomOr {d k} {ls : List (Literal V)} : ls.length ≤ k → DepthFanIn d k (.or (ls.map .lit))
  | bottomAnd {d k} {ls : List (Literal V)} : ls.length ≤ k → DepthFanIn d k (.and (ls.map .lit))
  | or {d k Θ} : (∀ θ ∈ Θ, DepthFanIn d k θ) → DepthFanIn (d + 1) k (.or Θ)
  | and {d k Θ} : (∀ θ ∈ Θ, DepthFanIn d k θ) → DepthFanIn (d + 1) k (.and Θ)

/-- A line is read as the disjunction of its formulas. -/
abbrev Line (V : Type) := List (Formula V)

/-- `Infers τ premises conclusion`: the clauses of `τ`, the logical axioms and the four rules. Weakening also reorders a line
and removes repetitions. -/
inductive Infers (τ : CNF V) : List (Line V) → Line V → Prop
  | clause {C} : C ∈ τ → Infers τ [] (C.map .lit)
  | excludedMiddle (y : V) : Infers τ [] [.lit (y, true), .lit (y, false)]
  | weaken {Γ Δ} : Γ ⊆ Δ → Infers τ [Γ] Δ
  | cut (φ Γ) : Infers τ [φ :: Γ, φ.neg :: Γ] Γ
  | or {θ Θ} (Γ) : θ ∈ Θ → Infers τ [θ :: Γ] (.or Θ :: Γ)
  | and (Θ Γ) : Infers τ (Θ.map (· :: Γ)) (.and Θ :: Γ)

/-- A derivation of the empty line from `τ`, in which all formulas are `Allowed`. -/
structure Refutation (Allowed : Formula V → Prop) (τ : CNF V) (lines : List (Line V)) : Prop where
  derivation : Derivation (Infers τ) lines
  empty : [] ∈ lines
  allowed : ∀ Γ ∈ lines, ∀ φ ∈ Γ, Allowed φ

/-- One more than the number of literals and gates in the line. -/
def Line.size (Γ : Line V) : ℕ := (Γ.map Formula.size).sum + 1

/-- The size of a derivation. -/
def size (lines : List (Line V)) : ℕ := (lines.map Line.size).sum

end LK
end DepthHierarchy
