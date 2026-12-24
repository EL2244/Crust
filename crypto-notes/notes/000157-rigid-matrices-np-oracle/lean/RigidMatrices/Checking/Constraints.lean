import RigidMatrices.Checking.Basic

/-!
# Lists of constraints on words

This is the form in which the universal system receives a verifier. At each index there are finitely many variables.
A constraint says that one of them is the result of an operation on two others.
-/

noncomputable section

namespace RigidMatrices

/-- The constants, the arithmetic operations, and the look-ups in the two tables. -/
inductive WordOperation
  | zero | one | logOrder | order | index | add | mul | input | guess
deriving DecidableEq

instance : Fintype WordOperation :=
  ⟨{.zero, .one, .logOrder, .order, .index, .add, .mul, .input, .guess}, fun o => by cases o <;> simp⟩

instance : Alphabet WordOperation := ⟨inferInstance⟩

/-- The result of an operation on `u` and `v`. -/
def WordOperation.eval (s : Environment) (u v : ℕ) : WordOperation → ℕ
  | zero => 0
  | one => 1
  | logOrder => s.logOrder
  | order => 2 ^ s.logOrder
  | index => s.index
  | add => u + v
  | mul => u * v
  | input => s.input u
  | guess => s.guess u

/-- A constraint on variables with names in `V`. -/
structure Constraint (V : Type) where
  operation : WordOperation
  (result first second : V)

/-- The values `y` of the variables satisfy the constraint. -/
def Constraint.Holds {V : Type} (k : Constraint V) (s : Environment) (y : V → ℕ) : Prop :=
  y k.result = k.operation.eval s (y k.first) (y k.second)

/-- The constraints `code` verify `P` at cost `T · (ν + 2) ^ c`. Soundness holds for numbers of any size, while for
completeness it is enough that words are `(ν + 2) ^ c` times as long as those of the input and the index. -/
structure Verifies (code : List (Constraint ℕ)) (c ν : ℕ) (input : ℕ → ℕ) (T : ℕ) (P : Prop) : Prop where
  sound : ∀ guess, (∀ x < (T + 1) * (ν + 2) ^ c, ∃ y, ∀ k ∈ code, k.Holds ⟨ν, input, guess, x⟩ y) → P
  complete : ∀ B, (∀ k, input k ≤ B) → P → ∃ guess : ℕ → ℕ, (∀ k, guess k ≤ (B + 2) ^ (ν + 2) ^ c) ∧
    ∀ x ≤ B, ∃ y : ℕ → ℕ, (∀ a, y a ≤ (B + 2) ^ (ν + 2) ^ c) ∧ ∀ k ∈ code, k.Holds ⟨ν, input, guess, x⟩ y

end RigidMatrices
