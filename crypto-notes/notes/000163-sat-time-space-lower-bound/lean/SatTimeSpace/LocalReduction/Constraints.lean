import SatTimeSpace.Background.Programs
/-!
# Clauses, and conditions on records

The reduction goes from a computation path to conditions on records, and from these to clauses. Only
the clauses are used outside it.
-/
namespace SatTimeSpace

/-! ## Formulas -/

/-- A sign and the index of a variable. -/
abbrev Literal := Bool × ℕ

abbrev Clause := Literal × Literal × Literal

def Clause.Holds (v : ℕ → Bool) (c : Clause) : Prop :=
  v c.1.2 = c.1.1 ∨ v c.2.1.2 = c.2.1.1 ∨ v c.2.2.2 = c.2.2.1

/-- The clause is over the first 2^k variables. -/
def Clause.Below (k : ℕ) (c : Clause) : Prop := c.1.2 < 2 ^ k ∧ c.2.1.2 < 2 ^ k ∧ c.2.2.2 < 2 ^ k

/-- The formula with the clauses `F 0`, …, `F (2^k - 1)` is satisfiable. -/
def Satisfiable (F : ℕ → Clause) (k : ℕ) : Prop := ∃ v, ∀ i < 2 ^ k, (F i).Holds v

/-! ## Records

A row of *units* holds words: `val u j` is word `j` of unit `u`. A *record* is five words. -/

/-- The table of a program, its short input, the logarithm of the length of its long input, and the
logarithm of the time. -/
abbrev RunDescription := Tree × Tree × Unary × Unary

/-- An equation (kind, j, v). Kinds 0 and 1 say that word `j` of this unit is the number `v`, or this
unit's word `v`. Kinds 3 and 2 say the same of word `j` of the next unit. -/
abbrev Equation := ℕ × ℕ × ℕ

def Equation.Holds (val : ℕ → ℕ → ℕ) (u : ℕ) (q : Equation) : Prop :=
  if q.1 = 0 then val u q.2.1 = q.2.2 else if q.1 = 1 then val u q.2.1 = val u q.2.2
  else if q.1 = 2 then val (u + 1) q.2.1 = val u q.2.2 else val (u + 1) q.2.1 = q.2.2

/-- The equation names only the first 32 words, and numbers of `w` bits. -/
def Equation.Ok (w : ℕ) (q : Equation) : Prop :=
  q.2.1 < 32 ∧ q.2.2 < 2 ^ w ∧ (q.1 = 1 ∨ q.1 = 2 → q.2.2 < 32)

/-- A rule is a list of equations. There are at most 32 rules of at most 32 equations. -/
def WellFormed (w : ℕ) (R : List (List Equation)) : Prop :=
  R.length ≤ 32 ∧ ∀ r ∈ R, r.length ≤ 32 ∧ ∀ q ∈ r, q.Ok w

/-- There are words of `w` bits such that each of 2^m units obeys one of its rules. Words 0 to 4 are
the record that the unit writes. The next three records are those that it reads, and each of them is
written by some unit. -/
def HasSolution (m w : ℕ) (R : ℕ → List (List Equation)) : Prop :=
  ∃ val : ℕ → ℕ → ℕ, (∀ u j, val u j < 2 ^ w) ∧ ∀ u < 2 ^ m,
    (∃ r ∈ R u, ∀ q ∈ r, q.Holds val u) ∧
    ∀ s < 3, ∃ u' < 2 ^ m, ∀ j < 5, val u (5 * (s + 1) + j) = val u' j

/-- The variables that are 1 modulo 4 hold 2^m records of `W` bits. Each of them equals one of the 2^m
records in the variables that are 0 modulo 4. -/
def Lookup (m W : ℕ) (v : ℕ → Bool) : Prop :=
  ∀ i < 2 ^ m, ∃ j < 2 ^ m, ∀ k < W, v (4 * (i * W + k) + 1) = v (4 * (j * W + k))

/-- Pairs are numbered row by row throughout the reduction. This recovers the row. -/
theorem mul_add_div_of_lt {i W k : ℕ} (h : k < W) : (i * W + k) / W = i :=
  Nat.div_eq_of_lt_le (by omega) (by linarith)

end SatTimeSpace
