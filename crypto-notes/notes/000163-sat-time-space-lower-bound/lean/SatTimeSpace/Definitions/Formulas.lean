import SatTimeSpace.Definitions.RAM
import Shared.ProofSystems.CNF
/-!
# Formulas as strings of bits, and the problems (Section 6.2 and Appendix B.1)

A time bound as fine as n^1.9 could depend on how formulas are written. So the theorems are stated
for a whole family of formats. It includes ambiguous ones, in which nothing can be solved and a lower
bound says nothing. The statement `SolvableAtAll` shows that DIMACS is not one of those.
-/
namespace SatTimeSpace
open ProofSystems (CNF)

/-- An encoding of CNF formulas: a base for the numerals, and a binary word for each symbol. The
words for the digits have one length. The other words are arbitrary, and may be empty. -/
structure Format where
  base : ℕ
  digit : ℕ → List Bool
  /-- Written before a variable: `sign false` if it is negated, and `sign true` if not. -/
  sign : Bool → List Bool
  (or and openClause closeClause endFormula betweenFormulas : List Bool)
  /-- If there is a header: the words before, between and after the two numbers in it. -/
  header : Option (List Bool × List Bool × List Bool)
  two_le_base : 2 ≤ base
  digit_length : ∃ k > 0, ∀ d < base, (digit d).length = k

/-- The digits of `n`, highest first, without leading zeros. -/
def Format.numeral (F : Format) (n : ℕ) : List Bool :=
  if n = 0 then F.digit 0 else (Nat.digits F.base n).reverse.flatMap F.digit

/-- The variables 0, 1, 2, … are written as 1, 2, 3, …. -/
def Format.clause (F : Format) (C : ProofSystems.Clause ℕ) : List Bool :=
  F.openClause ++ F.or.intercalate (C.map fun l => F.sign l.2 ++ F.numeral (l.1 + 1)) ++ F.closeClause

/-- The largest number that is written for a variable. -/
def numVariables (φ : CNF ℕ) : ℕ := φ.flatten.toFinset.sup fun l => l.1 + 1

/-- The text of a formula. The header states the numbers of variables and clauses. -/
def Format.write (F : Format) (φ : CNF ℕ) : List Bool :=
  (match F.header with
    | some (before, between, after) =>
      before ++ F.numeral (numVariables φ) ++ between ++ F.numeral φ.length ++ after
    | none => []) ++ F.and.intercalate (φ.map F.clause) ++ F.endFormula

/-- Is the formula satisfiable? -/
def SAT (F : Format) : Problem := fun x b => ∃ φ, x = F.write φ ∧ (b = true ↔ φ.Satisfiable)

/-- Every clause has three literals, on three distinct variables, and there are no more variables
than clauses. The fewer the instances, the stronger a lower bound. -/
def IsThreeCNF (φ : CNF ℕ) : Prop :=
  (∀ C ∈ φ, C.length = 3 ∧ (C.map Prod.fst).Nodup) ∧ numVariables φ ≤ φ.length

def ThreeSAT (F : Format) : Problem := fun x b =>
  ∃ φ, IsThreeCNF φ ∧ x = F.write φ ∧ (b = true ↔ φ.Satisfiable)

/-- Exactly one of two formulas is satisfiable. Is it the first? -/
def xSAT (F : Format) : Problem := fun x b =>
  ∃ φ ψ, IsThreeCNF φ ∧ IsThreeCNF ψ ∧ x = F.write φ ++ F.betweenFormulas ++ F.write ψ ∧
    (b = true ↔ φ.Satisfiable) ∧ (b = false ↔ ψ.Satisfiable)

/-! ## An example: the format that SAT solvers read -/

/-- A number in `width` bits, highest first. -/
def binary (width n : ℕ) : List Bool := (List.range width).reverse.map n.testBit

def ascii (s : String) : List Bool := s.toList.flatMap fun ch => binary 8 ch.toNat

def dimacs : Format where
  base := 10
  digit d := binary 8 ('0'.toNat + d)
  sign positive := if positive then [] else ascii "-"
  or := ascii " "
  and := []
  openClause := []
  closeClause := ascii " 0\n"
  endFormula := []
  betweenFormulas := []
  header := some (ascii "p cnf ", ascii " ", ascii "\n")
  two_le_base := by decide
  digit_length := ⟨8, by decide, fun _ _ => rfl⟩

/-! ## Formulas of fixed width

These are the easiest to read, and the easiest to reduce from. The paper's λ is `la`. -/

/-- Φ_λ: there are 2^λ clauses of three literals, over 2^λ variables. -/
def IsFixedSize (la : ℕ) (φ : CNF ℕ) : Prop :=
  φ.length = 2 ^ la ∧ ∀ C ∈ φ, C.length = 3 ∧ ∀ l ∈ C, l.1 < 2 ^ la

/-- Each literal is a sign bit followed by its variable in λ bits. -/
def fixedWidth (la : ℕ) (φ : CNF ℕ) : List Bool := φ.flatten.flatMap fun l => l.2 :: binary la l.1

def SAT₀ : Problem := fun x b =>
  ∃ la φ, IsFixedSize la φ ∧ x = fixedWidth la φ ∧ (b = true ↔ φ.Satisfiable)

def xSAT₀ : Problem := fun x b =>
  ∃ la φ ψ, IsFixedSize la φ ∧ IsFixedSize la ψ ∧ x = fixedWidth la φ ++ fixedWidth la ψ ∧
    (b = true ↔ φ.Satisfiable) ∧ (b = false ↔ ψ.Satisfiable)

end SatTimeSpace
