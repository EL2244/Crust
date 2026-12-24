/-!
# De Morgan formulas

Formulas of AND and OR gates with two arguments, with the negations pushed to the variables. This file uses only core Lean.
-/

namespace Complexity

/-- A formula in the variables `ι`. The literal `lit i b` says that the variable `i` has the value `b`. -/
inductive DeMorganFormula (ι : Type)
  | const (b : Bool)
  | lit (i : ι) (b : Bool)
  | and (F G : DeMorganFormula ι)
  | or (F G : DeMorganFormula ι)

namespace DeMorganFormula

variable {ι : Type}

def eval : DeMorganFormula ι → (ι → Bool) → Bool
  | const b, _ => b
  | lit i b, x => x i == b
  | and F G, x => F.eval x && G.eval x
  | or F G, x => F.eval x || G.eval x

/-- The number of occurrences of variables. -/
def size : DeMorganFormula ι → Nat
  | const _ => 0
  | lit _ _ => 1
  | and F G | or F G => F.size + G.size

/-- The largest number of gates on a path from the root. -/
def depth : DeMorganFormula ι → Nat
  | const _ | lit _ _ => 0
  | and F G | or F G => max F.depth G.depth + 1

/-- No variable is negated. -/
def IsMonotone : DeMorganFormula ι → Prop
  | const _ => True
  | lit _ b => b = true
  | and F G | or F G => F.IsMonotone ∧ G.IsMonotone

end DeMorganFormula

end Complexity
