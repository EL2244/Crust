import DepthHierarchy.Arithmetic.Numbers
/-!
# Tuples and literals as numbers

The codes make sense in any model of arithmetic. Tuples are never taken apart inside the model, so all that has to be known
about them there is that they are not too large.
-/
namespace DepthHierarchy.Arithmetic.Provable
variable {M : Type} [Numbers M]

/-- A pairing function that never takes the value 0. -/
def pair (x y : M) : M := (x + y) * (x + y) + x + 1

def tuple : List M → M
  | [] => 0
  | x :: xs => pair x (tuple xs)

/-- The literal "the variable `v` has the value `b`" is the number `2 v + b`. -/
def literal (v : M) (b : Bool) : M := bif b then 2 * v + 1 else 2 * v

/-- The literal `l` is true when the oracle is read as an assignment. -/
def IsTrue (α : M → Prop) (l : M) : Prop := α (half l) ↔ l ≠ 2 * half l

theorem isTrue_literal (α : M → Prop) (v : M) (b : Bool) : IsTrue α (literal v b) ↔ (α v ↔ b = true) := by
  cases b <;> simp [IsTrue, literal, (lt_succ (2 * v)).ne']

/-- A clause is a triple of literals, one of which has to be true. -/
def ClauseTrue (α : M → Prop) (C : Fin 3 → M) : Prop := IsTrue α (C 0) ∨ IsTrue α (C 1) ∨ IsTrue α (C 2)

theorem clauseTrue_iff (α : M → Prop) (x y z : M) : ClauseTrue α ![x, y, z] ↔ IsTrue α x ∨ IsTrue α y ∨ IsTrue α z := Iff.rfl

theorem clauseTrue_of_isTrue {α : M → Prop} {C : Fin 3 → M} : ∀ j, IsTrue α (C j) → ClauseTrue α C
  | 0, h => .inl h
  | 1, h => .inr (.inl h)
  | 2, h => .inr (.inr h)

theorem triple_entries {X : Type} (C : Fin 3 → X) : ![C 0, C 1, C 2] = C := FinVec.etaExpand_eq C

/-- The clause with the single literal `l`. -/
abbrev unitClause (l : M) : Fin 3 → M := ![l, l, l]

theorem pair_le_pair {x y x' y' : M} (h : x ≤ x') (h' : y ≤ y') : pair x y ≤ pair x' y' := by
  unfold pair
  gcongr

end DepthHierarchy.Arithmetic.Provable
