import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# Frege systems

Formulas, schematic rules, proofs and refutations, after Cook and Reckhow.
-/
namespace ProofSystems.Frege
variable {V W : Type}

/-- Formulas with variables, the constants 0 and 1, and the connectives ¬, ∧, ∨ and →. -/
inductive Formula (V : Type)
  | var (v : V)
  | const (b : Bool)
  | not (A : Formula V)
  | and (A B : Formula V)
  | or (A B : Formula V)
  | imp (A B : Formula V)
  deriving DecidableEq

namespace Formula

def eval (x : V → Bool) : Formula V → Bool
  | var v => x v
  | const b => b
  | not A => !A.eval x
  | and A B => A.eval x && B.eval x
  | or A B => A.eval x || B.eval x
  | imp A B => !A.eval x || B.eval x

def Tautology (A : Formula V) : Prop := ∀ x, A.eval x = true

/-- The number of symbols. Each occurrence of a variable, a constant or a connective counts once. -/
def size : Formula V → Nat
  | var _ | const _ => 1
  | not A => A.size + 1
  | and A B | or A B | imp A B => A.size + B.size + 1

/-- Substitution of formulas for variables. -/
def subst (σ : V → Formula W) : Formula V → Formula W
  | var v => σ v
  | const b => const b
  | not A => not (A.subst σ)
  | and A B => and (A.subst σ) (B.subst σ)
  | or A B => or (A.subst σ) (B.subst σ)
  | imp A B => imp (A.subst σ) (B.subst σ)

def literal : Literal V → Formula V
  | (v, true) => var v
  | (v, false) => not (var v)

/-- A formula that is not a disjunction is its own only disjunct. -/
def disjuncts : Formula V → List (Formula V)
  | or A B => A.disjuncts ++ B.disjuncts
  | A => [A]

/-- `A` is the disjunction of the literals of `C`, in any order, with any parentheses and with repetitions. The empty clause
is 0. -/
def IsClause (A : Formula V) (C : Clause V) : Prop :=
  (C = [] ∧ A = const false) ∨ ∀ B, B ∈ A.disjuncts ↔ B ∈ C.map literal

end Formula

/-- Every assignment that satisfies all of `Γ` satisfies `A`. -/
def Entails (Γ : List (Formula V)) (A : Formula V) : Prop := ∀ x, (∀ B ∈ Γ, B.eval x = true) → A.eval x = true

/-- A sound rule, such as modus ponens. An axiom scheme is a rule without premises. -/
structure Rule where
  premises : List (Formula Nat)
  conclusion : Formula Nat
  sound : Entails premises conclusion

/-- A finite list of sound rules. Lower bounds need nothing more; upper bounds also assume `System.Complete`. -/
abbrev System := List Rule

/-- A line is a hypothesis, or follows by a substitution instance of a rule. -/
inductive System.Infers (F : System) (Hypothesis : Formula V → Prop) : List (Formula V) → Formula V → Prop
  | hypothesis {A} : Hypothesis A → Infers F Hypothesis [] A
  | rule {r} (σ : Nat → Formula V) : r ∈ F → Infers F Hypothesis (r.premises.map (.subst σ)) (r.conclusion.subst σ)

/-- A derivation of `A` from no hypotheses. -/
def System.Proof (F : System) (A : Formula V) (lines : List (Formula V)) : Prop :=
  Derivation (F.Infers fun _ => False) lines ∧ A ∈ lines

/-- A derivation of the constant 0 from the clauses of `Φ`. -/
def System.Refutation (F : System) (Φ : CNF V) (lines : List (Formula V)) : Prop :=
  Derivation (F.Infers fun A => ∃ C ∈ Φ, A.IsClause C) lines ∧ .const false ∈ lines

/-- The size of a proof or refutation is its number of symbols, where a variable is one symbol. -/
def proofSize (lines : List (Formula V)) : Nat := (lines.map Formula.size).sum

end ProofSystems.Frege
