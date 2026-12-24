import Superquadratic.Expressions
import Superquadratic.Hiding.Assignment
/-!
# Base values and flips (Definition 10.1)

The effect of a labeling is followed up the tree of brackets. A variable flips at its own site if adding the labeling
changes it. An expression notices a site if one of its atoms flips there. Its bracket then flips there too if negating
all the atoms that flip in a window around the site changes its value.
-/
noncomputable section
namespace Superquadratic
open Classical

/-- The assignment a with the atoms in A negated. -/
def negateOn {V : Type} (A : Set (Atom V)) (a : Atom V → Bool) (α : Atom V) : Bool := if α ∈ A then !a α else a α

theorem negateOn_congr {V : Type} {A A' : Set (Atom V)} {a a' : Atom V → Bool} {α : Atom V} (hA : α ∈ A ↔ α ∈ A')
    (ha : a α = a' α) : negateOn A a α = negateOn A' a' α := by
  simp only [negateOn, hA, ha]

variable [Parameters]

/-- The tables, the background and λ₀. -/
structure Scene where
  tables : Tables
  background : Finset Labeling
  planted : Labeling

def World.scene (W : World) : Scene := ⟨W.tables, W.background, planted W.plantedSeed⟩

namespace Scene
variable (S : Scene)

/-- The base value of an atom and the places where it flips, defined together by recursion on the level. The four
equations at the end of this file are easier to read, and are all that is used. -/
def response : Atom Variable → Bool × (Labeling → Site → Prop)
  | .var v => (assignment S.tables S.background v, fun l x =>
      v.BelongsTo x ∧ assignment S.tables (insert l S.background) v ≠ assignment S.tables S.background v)
  | .bracket E =>
    let child α := if _ : α ∈ E.atoms then response α else default
    let low := {α | ∃ y : Site, y.height.val ≤ 6 * ρ E.level ∧ (child α).2 S.planted y}
    let near l (x : Site) := {α | ∃ y, x.dist y ≤ 3 * ρ E.level ∧ (child α).2 l y}
    let value A := E.eval (negateOn A fun α => (child α).1)
    (value low, fun l x => (∃ α ∈ E.atoms, (child α).2 l x) ∧ value (low ∪ near l x) ≠ value low)
termination_by α => α.level
decreasing_by exact Nat.lt_succ_of_le (Expression.level_le_of_mem_atoms ‹_›)

def base (α : Atom Variable) : Bool := (S.response α).1

/-- The atom flips at the place (l, x). -/
def Flips (α : Atom Variable) (l : Labeling) (x : Site) : Prop := (S.response α).2 l x

def Notices (E : Expression Variable) (l : Labeling) (x : Site) : Prop := ∃ α ∈ E.atoms, S.Flips α l x

/-- The set Low for an expression of level t. -/
def low (t : ℕ) : Set (Atom Variable) := {α | ∃ y : Site, y.height.val ≤ 6 * ρ t ∧ S.Flips α S.planted y}

/-- The set Near(l, x) for an expression of level t. -/
def near (t : ℕ) (l : Labeling) (x : Site) : Set (Atom Variable) := {α | ∃ y, x.dist y ≤ 3 * ρ t ∧ S.Flips α l y}

/-- E⟨A⟩, the value of E when the atoms in A are negated and the others have their base values. -/
def value (E : Expression Variable) (A : Set (Atom Variable)) : Bool := E.eval (negateOn A S.base)

variable {S} {v : Variable} {E : Expression Variable} {l : Labeling} {x : Site}

theorem base_var : S.base (.var v) = assignment S.tables S.background v := by rw [base, response]

theorem flips_var : S.Flips (.var v) l x ↔
    v.BelongsTo x ∧ assignment S.tables (insert l S.background) v ≠ assignment S.tables S.background v := by
  rw [Flips, response]

theorem base_bracket : S.base (.bracket E) = S.value E (S.low E.level) := by
  rw [base, response]
  exact Expression.eval_congr fun α hα => negateOn_congr (by simp [low, Flips, hα]) (by simp [base, hα])

theorem flips_bracket : S.Flips (.bracket E) l x ↔
    S.Notices E l x ∧ S.value E (S.low E.level ∪ S.near E.level l x) ≠ S.value E (S.low E.level) := by
  rw [Flips, response]
  refine and_congr (exists_congr fun α => and_congr_right fun hα => by simp [Flips, hα]) (not_congr (Eq.congr ?_ ?_))
  all_goals
    exact Expression.eval_congr fun α hα => negateOn_congr (by simp [low, near, Flips, hα]) (by simp [base, hα])

end Scene
end Superquadratic
