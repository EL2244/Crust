import Mathlib
import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# Frege systems with MOD_p gates (Section 6.1)

A `CNF` is a list of clauses, and a `Derivation` is a list of lines, each inferred from earlier ones. Both come from
the shared library. Its Frege systems have no counting gates, so formulas and rules are defined here.
-/
namespace FregeModP
open ProofSystems
variable {p : ℕ} {V W : Type}

/-- Formulas in the variables `V`, with constants, ¬, binary ∨ and ∧, and MOD_p gates of any fan-in. -/
inductive Formula (p : ℕ) (V : Type)
  | var (v : V)
  | const (b : Bool)
  | not (A : Formula p V)
  | or (A B : Formula p V)
  | and (A B : Formula p V)
  | mod (r : ZMod p) (args : List (Formula p V))

namespace Formula

/-- The truth value. `mod r args` is true if the number of true arguments is `r` modulo `p`. -/
def eval (x : V → Bool) : Formula p V → Bool
  | var v => x v
  | const b => b
  | not A => !A.eval x
  | or A B => A.eval x || B.eval x
  | and A B => A.eval x && B.eval x
  | mod r args => ((args.map (eval x)).count true : ZMod p) = r

/-- The number of occurrences of variables, constants and connectives. -/
def size : Formula p V → ℕ
  | var _ | const _ => 1
  | not A => A.size + 1
  | or A B | and A B => A.size + B.size + 1
  | mod _ args => (args.map size).sum + 1

def isOr : Formula p V → Bool
  | or _ _ => true
  | _ => false

def isAnd : Formula p V → Bool
  | and _ _ => true
  | _ => false

/-- The largest number of gates on a path. Negations are free, and an unbroken run of ∨s, or of ∧s, is one gate. -/
def depth : Formula p V → ℕ
  | var _ | const _ => 0
  | not A => A.depth
  | or A B => max (if A.isOr then A.depth else A.depth + 1) (if B.isOr then B.depth else B.depth + 1)
  | and A B => max (if A.isAnd then A.depth else A.depth + 1) (if B.isAnd then B.depth else B.depth + 1)
  | mod _ args => (args.map depth).foldr max 0 + 1

/-- Substitution of formulas for variables. -/
def subst (σ : V → Formula p W) : Formula p V → Formula p W
  | var v => σ v
  | const b => const b
  | not A => not (A.subst σ)
  | or A B => or (A.subst σ) (B.subst σ)
  | and A B => and (A.subst σ) (B.subst σ)
  | mod r args => mod r (args.map (subst σ))

/-- The formula has no MOD gates. -/
def ModFree : Formula p V → Prop
  | var _ | const _ => True
  | not A => A.ModFree
  | or A B | and A B => A.ModFree ∧ B.ModFree
  | mod _ _ => False

def iff (A B : Formula p V) : Formula p V := and (or (not A) B) (or (not B) A)

def literal : Literal V → Formula p V
  | (v, true) => var v
  | (v, false) => not (var v)

/-- A formula that is not a disjunction is its own only disjunct. -/
def disjuncts : Formula p V → List (Formula p V)
  | or A B => A.disjuncts ++ B.disjuncts
  | A => [A]

/-- `A` is the disjunction of the literals of `C`, in any order and with any parentheses and repetitions. The empty
clause is 0. -/
def IsClause (A : Formula p V) (C : Clause V) : Prop :=
  (C = [] ∧ A = const false) ∨ ∀ B, B ∈ A.disjuncts ↔ B ∈ C.map literal

end Formula

/-- Every assignment that satisfies all of `Γ` satisfies `A`. -/
def Entails (Γ : List (Formula p V)) (A : Formula p V) : Prop := ∀ x, (∀ B ∈ Γ, B.eval x = true) → A.eval x = true

/-- A sound rule, such as modus ponens. An axiom scheme is a rule without premises. -/
structure Rule (p : ℕ) where
  premises : List (Formula p ℕ)
  conclusion : Formula p ℕ
  sound : Entails premises conclusion

/-- A Frege system with MOD_p gates has finitely many sound rules, and the MOD_p axioms (Definition 6.1). -/
abbrev System (p : ℕ) := List (Rule p)

/-- The MOD_p axioms define the gates one argument at a time. -/
inductive ModAxiom : Formula p V → Prop
  | zero : ModAxiom (.mod 0 [])
  | nonzero (r : ZMod p) : r ≠ 0 → ModAxiom (.not (.mod r []))
  | step (r : ZMod p) (args : List (Formula p V)) (A : Formula p V) :
      ModAxiom (.iff (.mod r (args ++ [A])) (.or (.and (.mod r args) (.not A)) (.and (.mod (r - 1) args) A)))

/-- The size of a refutation is its number of symbols. -/
def proofSize (lines : List (Formula p V)) : ℕ := (lines.map Formula.size).sum

namespace System

/-- A line is a hypothesis or a MOD_p axiom, or follows from its premises by an instance of a rule. -/
inductive Infers (F : System p) (Hypothesis : Formula p V → Prop) : List (Formula p V) → Formula p V → Prop
  | hypothesis {A} : Hypothesis A → Infers F Hypothesis [] A
  | modAxiom {A} : ModAxiom A → Infers F Hypothesis [] A
  | rule {r} (σ : ℕ → Formula p V) : r ∈ F → Infers F Hypothesis (r.premises.map (.subst σ)) (r.conclusion.subst σ)

/-- A depth-`d` refutation derives the constant 0 from the clauses of `Φ` (Definition 6.2). Its lines are in the
variables `V`; more variables would not help (`further_variables`). -/
structure Refutation (F : System p) (Φ : CNF V) (d : ℕ) (lines : List (Formula p V)) : Prop where
  derivation : Derivation (F.Infers fun A => ∃ C ∈ Φ, A.IsClause C) lines
  false_mem : .const false ∈ lines
  depth_le : ∀ A ∈ lines, A.depth ≤ d

/-- A lower bound: every depth-`d` refutation of `Φ` has size at least `S`. -/
def NeedsSize (F : System p) (Φ : CNF V) (d : ℕ) (S : ℝ) : Prop :=
  ∀ lines, F.Refutation Φ d lines → S ≤ proofSize lines

/-- An upper bound: some depth-`d` refutation of `Φ` has size at most `S`. -/
def RefutesInSize (F : System p) (Φ : CNF V) (d S : ℕ) : Prop :=
  ∃ lines, F.Refutation Φ d lines ∧ proofSize lines ≤ S

/-- On formulas without MOD gates, the rules are implicationally complete in the sense of Cook and Reckhow. No lower
bound assumes this. -/
def Complete (F : System p) : Prop :=
  ∀ (Γ : List (Formula p ℕ)) (A : Formula p ℕ), (∀ B ∈ A :: Γ, B.ModFree) → Entails Γ A →
    ∃ lines, Derivation (F.Infers (· ∈ Γ)) lines ∧ A ∈ lines ∧ ∀ B ∈ lines, B.ModFree

/-- In constant depth, `F` polynomially simulates `G`: whatever `G` refutes in depth `d`, the system `F` refutes in
some depth `d'`, with a size that is polynomial in the sizes of that refutation and of the CNF. -/
def Simulates {q : ℕ} (F : System p) (G : System q) : Prop :=
  ∀ d, ∃ d' c : ℕ, ∀ (V : Type) (Φ : CNF V) (S : ℕ),
    G.RefutesInSize Φ d S → F.RefutesInSize Φ d' ((S + Φ.size) ^ c + c)

end System
end FregeModP
