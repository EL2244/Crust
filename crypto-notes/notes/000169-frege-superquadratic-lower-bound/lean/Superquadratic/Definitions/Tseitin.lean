import Mathlib
import Shared.ProofSystems.Frege.Basic
import Shared.ProofSystems.FregeDepth
import Superquadratic.Definitions.Formulas
/-!
# Writing formulas, and Tseitin's encoding
-/
namespace Superquadratic
open ProofSystems.Frege
variable {V α : Type}

scoped prefix:max "∼" => Formula.not
scoped infixr:69 " ⋏ " => Formula.and
scoped infixr:68 " ⋎ " => Formula.or
scoped infixr:60 " ⇒ " => Formula.imp

/-- Equivalence is an abbreviation, not a connective. -/
def iff (A B : Formula V) : Formula V := (∼A ⋎ B) ⋏ (∼B ⋎ A)
/-- Addition modulo two. -/
def plus (A B : Formula V) : Formula V := ∼(iff A B)
/-- The conjunction of `f a` over a list. -/
def all (l : List α) (f : α → Formula V) : Formula V := (l.map f).foldr .and (.const true)
/-- The disjunction of `f a` over a list. -/
def any (l : List α) (f : α → Formula V) : Formula V := (l.map f).foldr .or (.const false)
/-- Two strings are equal. -/
def equal {n : ℕ} (A B : Fin n → Formula V) : Formula V := all (List.finRange n) fun k => iff (A k) (B k)
/-- A string of constants. -/
def constants {n : ℕ} (a : Fin n → ZMod 2) (k : Fin n) : Formula V := .const (a k = 1)

/-- Joins the first formula with the second, the third with the fourth, and so on. -/
def pairUp : List (Formula V) → List (Formula V)
  | A :: B :: rest => (A ⋎ B) :: pairUp rest
  | rest => rest

theorem length_pairUp (l : List (Formula V)) : (pairUp l).length = (l.length + 1) / 2 := by
  fun_induction pairUp l with
  | case1 A B rest ih => simp only [List.length_cons, ih]; omega
  | case2 rest short => rcases rest with _ | ⟨A, _ | ⟨B, rest⟩⟩; exacts [by simp, by simp, (short A B rest rfl).elim]

/-- The disjunction of a list as a balanced tree: pair up until one formula is left. -/
def balancedOr : List (Formula V) → Formula V
  | [] => .const false
  | [A] => A
  | A :: B :: rest => balancedOr (pairUp (A :: B :: rest))
termination_by l => l.length
decreasing_by simp only [length_pairUp, List.length_cons]; omega

/-- The ways in which the variable of a formula can have the wrong value, given those of its immediate subformulas. The
literal `has A a` says that the variable of A has the value a. -/
def faults (has : Formula V → Bool → Formula ℕ) (C : Formula V) : List (Formula ℕ) :=
  let gate (A B : Formula V) (op : Bool → Bool → Bool) :=
    [false, true].flatMap fun a => [false, true].map fun b => has A a ⋏ has B b ⋏ has C (!op a b)
  match C with
  | .var _ => []
  | .const c => [has C (!c)]
  | .not A => [false, true].map fun a => has A a ⋏ has C a
  | .and A B => gate A B (· && ·)
  | .or A B => gate A B (· || ·)
  | .imp A B => gate A B (!· || ·)

/-- The 3-DNF that denies a list of constraints. Each subformula has a variable, numbered by its first occurrence. The
terms say that the variable of a whole constraint is false, or that some variable has the wrong value. -/
def tseitin [DecidableEq V] (constraints : List (Formula V)) : Formula ℕ :=
  let names := constraints.flatMap Formula.subformulas
  let has (A : Formula V) (a : Bool) : Formula ℕ := .literal (names.idxOf A, a)
  balancedOr (constraints.map (has · false) ++ names.flatMap (faults has))

end Superquadratic
