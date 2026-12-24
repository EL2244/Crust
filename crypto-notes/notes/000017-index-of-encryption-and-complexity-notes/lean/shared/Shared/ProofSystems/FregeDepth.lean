import Shared.ProofSystems.Frege
/-!
# Bounded-depth Frege

For depth, ∨ and ∧ have unbounded fan-in, negations are free, and `A → B` is read as `¬A ∨ B`. There are two conventions. For `depth`
a negation always ends a layer, and for `alternations` it is pushed down first. The second number is the smaller, so
it gives the stronger lower bounds. The depth of a refutation is the largest depth of a line.
-/
namespace ProofSystems.Frege
variable {V : Type}
namespace Formula

def isOr : Formula V → Bool
  | or _ _ | imp _ _ => true
  | _ => false

def isAnd : Formula V → Bool
  | and _ _ => true
  | _ => false

/-- The largest number of ∨ and ∧ gates on a path, where an unbroken run of ∨s, or of ∧s, counts once. A clause has depth at
most 1, and a CNF at most 2. -/
def depth : Formula V → Nat
  | var _ | const _ => 0
  | not A => A.depth
  | and A B => max (if A.isAnd then A.depth else A.depth + 1) (if B.isAnd then B.depth else B.depth + 1)
  | or A B => max (if A.isOr then A.depth else A.depth + 1) (if B.isOr then B.depth else B.depth + 1)
  | imp A B => max (A.depth + 1) (if B.isOr then B.depth else B.depth + 1)

/-- `A.pushNot true` is `A`, and `A.pushNot false` is `¬A`, with the negations moved to the variables by De Morgan's laws. -/
def pushNot : Formula V → Bool → Formula V
  | var v, sign => literal (v, sign)
  | const b, sign => const (b == sign)
  | not A, sign => A.pushNot (!sign)
  | and A B, sign => (if sign then and else or) (A.pushNot sign) (B.pushNot sign)
  | or A B, sign => (if sign then or else and) (A.pushNot sign) (B.pushNot sign)
  | imp A B, sign => (if sign then or else and) (A.pushNot (!sign)) (B.pushNot sign)

/-- The number of alternating layers of ∧ and ∨ once the negations are at the variables. It is at most `depth`, for which a
negation breaks a run. -/
def alternations (A : Formula V) : Nat := (A.pushNot true).depth

def subformulas (A : Formula V) : List (Formula V) :=
  A :: match A with
    | var _ | const _ => []
    | not B => B.subformulas
    | and B C | or B C | imp B C => B.subformulas ++ C.subformulas

end Formula

/-- The number of distinct subformulas of the lines. It is at most `proofSize`. -/
def distinctSubformulas [DecidableEq V] (lines : List (Formula V)) : Nat :=
  (lines.flatMap Formula.subformulas).eraseDups.length

end ProofSystems.Frege
