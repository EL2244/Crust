import Mathlib
import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# Cutting planes

The system of Cook, Coullard and Turán in the form usual in proof complexity, and its semantic version. The length of a
refutation is `lines.length`, whatever the size of the coefficients.
-/
namespace ProofSystems.CuttingPlanes
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The inequality `∑ v, coeff v * x v ≥ bound`. -/
@[ext] structure Inequality (V : Type) where
  coeff : V → ℤ
  bound : ℤ

def Inequality.Holds (I : Inequality V) (x : V → Bool) : Prop := I.bound ≤ ∑ v, I.coeff v * (x v).toInt

/-- The literals of the clause add up to at least 1, where `¬v` is read as `1 - v`. -/
def ofClause (C : Clause V) : Inequality V where
  coeff v := (if (v, true) ∈ C then 1 else 0) - if (v, false) ∈ C then 1 else 0
  bound := 1 - ∑ v, if (v, false) ∈ C then 1 else 0

/-- The clauses of `Φ`, and `v ≥ 0` and `-v ≥ -1` for every variable. -/
inductive Axiom (Φ : CNF V) : Inequality V → Prop
  | clause {C} : C ∈ Φ → Axiom Φ (ofClause C)
  | nonneg (v : V) : Axiom Φ ⟨fun u => if u = v then 1 else 0, 0⟩
  | le_one (v : V) : Axiom Φ ⟨fun u => if u = v then -1 else 0, -1⟩

/-- Add two lines, multiply a line by a positive integer, or divide a line by a positive integer that divides all its
coefficients and round the bound up: `(b + c - 1) / c` is `⌈b / c⌉`. -/
inductive Infers (Φ : CNF V) : List (Inequality V) → Inequality V → Prop
  | given {I} : Axiom Φ I → Infers Φ [] I
  | add (I J : Inequality V) : Infers Φ [I, J] ⟨fun v => I.coeff v + J.coeff v, I.bound + J.bound⟩
  | multiply (I : Inequality V) {c : ℤ} : 0 < c → Infers Φ [I] ⟨fun v => c * I.coeff v, c * I.bound⟩
  | divide (a : V → ℤ) (b : ℤ) {c : ℤ} : 0 < c → Infers Φ [⟨fun v => c * a v, b⟩] ⟨a, (b + c - 1) / c⟩

/-- In semantic cutting planes, a line holds at every 0/1 point where two premises hold. The premises may be equal. -/
inductive SemanticInfers (Φ : CNF V) : List (Inequality V) → Inequality V → Prop
  | given {I} : Axiom Φ I → SemanticInfers Φ [] I
  | implied {I J K : Inequality V} : (∀ x, I.Holds x → J.Holds x → K.Holds x) → SemanticInfers Φ [I, J] K

/-- The inequality `0 ≥ 1`. -/
def contradiction : Inequality V := ⟨fun _ => 0, 1⟩

def Refutation (Φ : CNF V) (lines : List (Inequality V)) : Prop := Derivation (Infers Φ) lines ∧ contradiction ∈ lines

def SemanticRefutation (Φ : CNF V) (lines : List (Inequality V)) : Prop :=
  Derivation (SemanticInfers Φ) lines ∧ contradiction ∈ lines

end ProofSystems.CuttingPlanes
