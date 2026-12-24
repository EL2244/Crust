import Vrf.Hash.Statement.Model
/-! # The points that an algorithm hashes, and the collision in two runs -/
namespace Vrf.Hash
variable {P N α : Type}
/-- A result with the list of the points hashed for it, in order. -/
def Log (P α : Type) := α × List P
instance : Monad (Log P) := { pure a := (a, []), bind u f := ((f u.1).1, u.2 ++ (f u.1).2) }
/-- The fixed hash g, which notes its point. -/
def noted (g : P → N) (x : P) : Log P N := (g x, [x])
/-- The last place where two lists of points differ. It serves runs of one length. -/
def lastDiff [DecidableEq P] : List P → List P → Option (P × P)
  | a :: l, b :: l' => (lastDiff l l').or (if a = b then none else some (a, b))
  | _, _ => none
deriving instance DecidableEq for Point
/-- Two points with one hash. -/
def Collides (g : P → N) (u : P × P) : Prop := u.1 ≠ u.2 ∧ g u.1 = g u.2
end Vrf.Hash
