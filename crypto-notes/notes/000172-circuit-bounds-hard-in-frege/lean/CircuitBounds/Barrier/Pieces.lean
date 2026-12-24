import CircuitBounds.Barrier.Rules
import Shared.Complexity.Definitions.DecisionTree
/-!
# Evaluating a formula piece by piece

Work upward from the variables of a formula. Whenever the part at hand has more than `m` symbols, ask for its value, and replace
it by the answer. This is a decision tree with at most `size / m` questions, each about a formula of size at most `2m + 1`.
-/
namespace CircuitBounds.Barrier
open ProofSystems Frege
variable {V : Type} {m h h' r r' : ℕ}

/-- A procedure asks for the values of formulas, and ends with the formula that is left to evaluate. -/
abbrev Procedure (V : Type) := Complexity.DecisionTree (Formula V) (Formula V)

/-- Run a procedure, and go on from the formula that it ends with. -/
def andThen : Procedure V → (Formula V → Procedure V) → Procedure V
  | .leaf P, rest => rest P
  | .query Q next, rest => .query Q fun b => andThen (next b) rest

/-- Replace a piece by its value if it has more than `m` symbols. -/
def cut (m : ℕ) (P : Formula V) : Procedure V := if P.size ≤ m then .leaf P else .query P fun b => .leaf (.const b)

def pieces (m : ℕ) : Formula V → Procedure V
  | .var v => .leaf (.var v)
  | .const b => .leaf (.const b)
  | .not A => andThen (pieces m A) fun P => cut m P.not
  | .and A B => andThen (pieces m A) fun P => andThen (pieces m B) fun Q => cut m (P.and Q)
  | .or A B => andThen (pieces m A) fun P => andThen (pieces m B) fun Q => cut m (P.or Q)
  | .imp A B => andThen (pieces m A) fun P => andThen (pieces m B) fun Q => cut m (P.imp Q)

theorem pieces_apply (op : Binary) (A B : Formula V) :
    pieces m (op.apply A B) = andThen (pieces m A) fun P => andThen (pieces m B) fun Q => cut m (op.apply P Q) := by
  cases op <;> rfl

/-- After at most `h` questions, the procedure ends with a formula of size exactly `r`. -/
inductive Ends (r : ℕ) : ℕ → Procedure V → Prop
  | leaf {h : ℕ} {P : Formula V} : P.size = r → Ends r h (.leaf P)
  | query {h : ℕ} (Q : Formula V) {next : Bool → Procedure V} : (∀ b, Ends r h (next b)) → Ends r (h + 1) (.query Q next)

variable {T : Procedure V}

theorem Ends.add (ends : Ends r h T) (extra : ℕ) : Ends r (h + extra) T := by
  induction ends with
  | leaf size => exact .leaf size
  | query Q _ ih => exact Nat.add_right_comm .. ▸ .query Q ih

theorem Ends.andThen {rest : Formula V → Procedure V} (ends : Ends r h T) (later : ∀ P, P.size = r → Ends r' h' (rest P)) :
    Ends r' (h' + h) (andThen T rest) := by
  induction ends with
  | leaf size => exact (later _ size).add _
  | query Q _ ih => exact .query Q ih

theorem cut_ends (pos : 0 < m) (size : ℕ) :
    ∃ h r, h ≤ 1 ∧ h * m + r ≤ size ∧ r ≤ m ∧ ∀ P : Formula V, P.size = size → Ends r h (cut m P) := by
  by_cases small : size ≤ m
  · exact ⟨0, size, by omega, by omega, small, fun P e => by rw [cut, ite_eq_left (e ▸ small)]; exact .leaf e⟩
  · exact ⟨1, 1, le_rfl, by omega, pos, fun P e => by rw [cut, ite_eq_right (e ▸ small)]; exact .query P fun _ => .leaf rfl⟩

/-- **Each question disposes of `m` symbols,** and at most `m` are left at the end. -/
theorem pieces_ends (pos : 0 < m) (A : Formula V) : ∃ h r, h * m + r ≤ A.size ∧ r ≤ m ∧ Ends r h (pieces m A) := by
  induction A using formula_induction with
  | var | const => exact ⟨0, 1, by simp [Formula.size], pos, .leaf rfl⟩
  | not A ih =>
    obtain ⟨h, r, used, -, ends⟩ := ih
    obtain ⟨h', r', -, used', short, last⟩ := cut_ends (V := V) pos (r + 1)
    exact ⟨h' + h, r', by rw [Formula.size]; linarith, short, ends.andThen fun P e => last P.not (congrArg (· + 1) e)⟩
  | binary op A B left right =>
    obtain ⟨⟨h₁, r₁, used₁, -, ends₁⟩, h₂, r₂, used₂, -, ends₂⟩ := And.intro left right
    obtain ⟨h', r', -, used', short, last⟩ := cut_ends (V := V) pos (r₁ + r₂ + 1)
    rw [pieces_apply, op.size_apply]
    exact ⟨h' + h₂ + h₁, r', by linarith, short, ends₁.andThen fun P e => ends₂.andThen fun Q e' => last _ (by simp [e, e'])⟩

end CircuitBounds.Barrier
