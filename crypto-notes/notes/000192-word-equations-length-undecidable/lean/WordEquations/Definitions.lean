import Mathlib

/-!
# Word equations with length constraints

The alphabet is a type `α`, a word is a `List α`, and the variables are X₀, X₁, X₂, … A substitution `σ` puts the word
`σ n`, possibly empty, in place of Xₙ.
-/

namespace WordEquations

variable {α ι : Type}

/-! ## Word equations -/

/-- A string of letters and variables. -/
abbrev Pattern (α : Type) := List (α ⊕ ℕ)

/-- The letter `a`, as a symbol of such a string. -/
@[match_pattern] abbrev letter (a : α) : α ⊕ ℕ := .inl a

/-- The variable Xₙ. -/
@[match_pattern] abbrev var (n : ℕ) : α ⊕ ℕ := .inr n

/-- The word that a string of letters and variables becomes under the substitution `σ`. -/
def substitute (σ : ℕ → List α) (E : Pattern α) : List α :=
  E.flatMap fun
    | letter a => [a]
    | var n => σ n

/-- The indices of the variables in a string, listed once for each occurrence. -/
def occurrences (E : Pattern α) : List ℕ := E.filterMap Sum.getRight?

/-- An equation between two strings of letters and variables. -/
structure WordEquation (α : Type) where
  left : Pattern α
  right : Pattern α

/-- The substitution `σ` makes the two sides equal. -/
def WordEquation.IsSolution (E : WordEquation α) (σ : ℕ → List α) : Prop :=
  substitute σ E.left = substitute σ E.right

/-- Each variable occurs at most once on each side. -/
def WordEquation.IsRegular (E : WordEquation α) : Prop :=
  (occurrences E.left).Nodup ∧ (occurrences E.right).Nodup

/-- The two sides have the same variables, and each of them occurs exactly once on each side. -/
def WordEquation.IsStrictlyRegular (E : WordEquation α) : Prop :=
  (occurrences E.left).Nodup ∧ (occurrences E.left).Perm (occurrences E.right)

/-- The indices of the variables that occur in the equation. -/
def WordEquation.variables (E : WordEquation α) : List ℕ :=
  occurrences E.left ++ occurrences E.right

/-! ## Length constraints -/

/-- An affine form with integer coefficients. The pair `(c, i)` stands for the term `c * x i`. -/
structure AffineForm (ι : Type) where
  terms : List (ℤ × ι)
  const : ℤ

/-- The value of an affine form at a vector of natural numbers. -/
def AffineForm.eval (f : AffineForm ι) (x : ι → ℕ) : ℤ :=
  (f.terms.map fun (c, i) => c * (x i : ℤ)).sum + f.const

/-- One word equation with finitely many length constraints. The form `f` stands for the constraint
f(|X₀|, |X₁|, …) = 0. As in the paper's first example, it may mention variables that the equation does not. This adds
no power, since such a variable could be put in front of both sides. -/
structure ConstrainedEquation (α : Type) where
  equation : WordEquation α
  constraints : List (AffineForm ℕ)

/-- The substitution `σ` solves the equation and satisfies the constraints. -/
def ConstrainedEquation.IsSolution (I : ConstrainedEquation α) (σ : ℕ → List α) : Prop :=
  I.equation.IsSolution σ ∧ ∀ f ∈ I.constraints, f.eval (fun n => (σ n).length) = 0

/-- Every variable of the equation or of the constraints occurs exactly once on each side of the equation. -/
def ConstrainedEquation.IsStrictlyRegular (I : ConstrainedEquation α) : Prop :=
  I.equation.IsStrictlyRegular ∧ ∀ f ∈ I.constraints, ∀ t ∈ f.terms, t.2 ∈ I.equation.variables

/-- The values that |X₀| takes in solutions that satisfy the constraints. -/
def ConstrainedEquation.firstLengths (I : ConstrainedEquation α) : Set ℕ :=
  {n | ∃ σ, I.IsSolution σ ∧ (σ 0).length = n}

/-- The other usual form of the problem: a system of word equations in which the pair `(i, j)` stands for the
constraint |Xᵢ| = |Xⱼ|. -/
structure EqualLengthSystem (α : Type) where
  equations : List (WordEquation α)
  equalLengths : List (ℕ × ℕ)

/-- The substitution `σ` solves all the equations and satisfies the constraints. -/
def EqualLengthSystem.IsSolution (I : EqualLengthSystem α) (σ : ℕ → List α) : Prop :=
  (∀ E ∈ I.equations, E.IsSolution σ) ∧ ∀ p ∈ I.equalLengths, (σ p.1).length = (σ p.2).length

/-! ## How these are given to an algorithm

Mathlib's algorithms work on numbered (`Primcodable`) types. Each structure has the number of the pair of its fields. -/

instance [Primcodable α] : Primcodable (WordEquation α) :=
  .ofEquiv (Pattern α × Pattern α) { toFun E := (E.left, E.right), invFun p := ⟨p.1, p.2⟩ }

instance [Primcodable ι] : Primcodable (AffineForm ι) :=
  .ofEquiv (List (ℤ × ι) × ℤ) { toFun f := (f.terms, f.const), invFun p := ⟨p.1, p.2⟩ }

instance [Primcodable α] : Primcodable (ConstrainedEquation α) :=
  .ofEquiv (WordEquation α × List (AffineForm ℕ)) { toFun I := (I.equation, I.constraints), invFun p := ⟨p.1, p.2⟩ }

instance [Primcodable α] : Primcodable (EqualLengthSystem α) :=
  .ofEquiv (List (WordEquation α) × List (ℕ × ℕ)) { toFun I := (I.equations, I.equalLengths), invFun p := ⟨p.1, p.2⟩ }

/-- A polynomial is given as the set of its terms, each a nonzero coefficient with its list of exponents. Mathlib
numbers a finite set by the list of the gaps between the numbers of its members (`Denumerable.finset`). -/
def termsOf {d : ℕ} (f : MvPolynomial (Fin d) ℤ) : Finset (ℤ × List ℕ) :=
  f.support.image fun s => (f.coeff s, List.ofFn s)

end WordEquations
