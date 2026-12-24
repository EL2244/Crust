import OneInstance.Definitions.LWE

/-!
# Trials and votes (Section 6.2)

A trial disguises a system of equations in a few layers and then runs the test. Each layer turns one test on systems into
another, so it can be studied alone. Nothing here depends on the field or on the sizes.
-/

noncomputable section
namespace OneInstance
open Matrix

/-- A test that reads a system of linear equations. -/
abbrev SystemTest (F rows columns : Type) := System F rows columns → Law Bool

variable {F rows spare columns n l : Type} [Field F] [Fintype F] [Fintype rows] [Fintype spare] [Fintype columns]
  [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]

/-! ## Ideal rates -/

/-- The probability that the test accepts a new, uniform matrix with the right-hand side that has the solution `e`. -/
def idealRate (T : SystemTest F rows columns) (e : columns → F) : ℝ :=
  (unif (Matrix rows columns F)).ex fun M => (T (M, M *ᵥ e)).mass true

/-- The probability that the test accepts a uniform matrix with a uniform right-hand side. -/
def uniformRate (T : SystemTest F rows columns) : ℝ :=
  (unif (Matrix rows columns F)).ex fun M => (unif (rows → F)).ex fun y => (T (M, y)).mass true

/-! ## The layers of a trial -/

/-- The row operations that turn the columns of `M` into the first unit vectors, if its top square is invertible. -/
def rowOperations (M : Matrix (n ⊕ l) n F) : Matrix (n ⊕ l) (n ⊕ l) F :=
  fromBlocks M.toRows₁⁻¹ 0 (-(M.toRows₂ * M.toRows₁⁻¹)) 1

open Classical in
/-- **Eliminating** returns to the form of LWE. It rejects if the top left square is singular. Otherwise it turns the left
half of the columns into unit vectors, and runs `D` on the right half. -/
def eliminated (D : SystemTest F (n ⊕ l) n) : SystemTest F (n ⊕ l) (n ⊕ n) := fun (M, y) =>
  let U := rowOperations M.toCols₁
  if IsUnit M.toBlocks₁₁ then D (U * M.toCols₂, U *ᵥ y) else .pure false

/-- **Shuffling** applies a uniform signed permutation to the columns. -/
def shuffled (T : SystemTest F rows columns) : SystemTest F rows columns := fun (M, y) =>
  (unif (Shuffle columns)).bind fun σ => T (of fun i => shuffle σ (M i), y)

/-- The paper's procedure Run. -/
def run (D : SystemTest F (n ⊕ l) n) : SystemTest F (n ⊕ l) (n ⊕ n) := shuffled (eliminated D)

/-- **Guessing** that the entry `j` of the solution is `g` adds a uniform vector `v` to the column `j`, and `g v` to the
right-hand side. -/
def guessed [DecidableEq columns] (j : columns) (g : F) (T : SystemTest F rows columns) : SystemTest F rows columns :=
  fun (M, y) => (unif (rows → F)).bind fun v => T (M.updateCol j (M.col j + v), y + g • v)

/-- **Mixing** adds random combinations of the spare rows to the other rows, and then drops the spare rows. -/
def mixed (T : SystemTest F rows columns) : SystemTest F (rows ⊕ spare) columns := fun (H, y) =>
  (unif (Matrix rows spare F)).bind fun B =>
    T (H.toRows₁ + B * H.toRows₂, y ∘ .inl + B *ᵥ (y ∘ .inr))

/-! ## Votes -/

/-- The number of trials that accepted. -/
def acceptances {R : ℕ} (results : Fin R → Bool) : ℕ := (Finset.univ.filter fun i => results i).card

/-- A candidate with the highest count, or zero if there are no candidates. -/
def winner {Y : Type} [Zero Y] {candidates : Finset Y} (count : candidates → ℕ) : Y :=
  (Finset.univ.toList.argmax count).elim 0 Subtype.val

/-- A vote makes `R` trials for each candidate, and keeps a candidate with the most acceptances. -/
def vote {Y : Type} [Zero Y] (R : ℕ) (candidates : Finset Y) (trial : Y → Law Bool) : Law Y :=
  (Law.pi fun y : candidates => (trial y).iid (Fin R)).map fun results => winner fun y => acceptances (results y)

end OneInstance
