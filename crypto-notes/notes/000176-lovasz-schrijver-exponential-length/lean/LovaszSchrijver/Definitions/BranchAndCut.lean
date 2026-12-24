import Mathlib
import Shared.ProofSystems.LovaszSchrijver

/-!
# The system LS_bc (Definition 3.2), three stronger rules (Proposition 8.1), and steps between linear lines

LS and LS₊ themselves are defined in `Shared.ProofSystems.LovaszSchrijver`. The system LS_bc adds cutting planes,
branching on variables and more general products. Its polynomials are regarded as functions on 0/1 points, so the
equations `w² = w` are free.
-/

noncomputable section

namespace LSLowerBound.BranchAndCut
open ProofSystems

/-- The inequality `f ≥ 0`, asserted at the 0/1 points that extend the partial assignment `context`. -/
structure Line (V : Type) where
  context : V → Option Bool
  f : (V → Bool) → ℝ

variable {V : Type}

/-- The literal `w` or `1 - w`, as a function. -/
def literal (w : Literal V) (x : V → Bool) : ℝ := if x w.1 = w.2 then 1 else 0

namespace Line

/-- The points that extend the context. -/
def points (l : Line V) : Set (V → Bool) := {x | ∀ v b, l.context v = some b → x v = b}

/-- The context of `p` is contained in that of `l`, so that `p` may be used to derive `l`. -/
def Serves (p l : Line V) : Prop := ∀ v b, p.context v = some b → l.context v = some b

/-- In its context, the line is `g ≥ 0`. -/
def Is (l : Line V) (g : (V → Bool) → ℝ) : Prop := Set.EqOn l.f g l.points

/-- In its context, the line is a linear inequality. -/
def Linear (l : Line V) : Prop := ∃ g, HasCubeDegreeLE g 1 ∧ l.Is g

/-- `p` is the inequality of `l`, under the further assumption that `v` has the value `b`. -/
def IsCase [DecidableEq V] (p l : Line V) (v : V) (b : Bool) : Prop :=
  p.context = Function.update l.context v (some b) ∧ p.Is l.f

end Line

variable [DecidableEq V]

/-- The rules of LS_bc: `Infers Φ premises conclusion`. -/
inductive Infers (Φ : CNF V) : List (Line V) → Line V → Prop
  /-- The literals of a clause add up to at least 1. -/
  | clause {l : Line V} {C : Clause V} : C ∈ Φ → l.Is (fun x => ∑ w ∈ C.toFinset, literal w x - 1) → Infers Φ [] l
  /-- A product of literals, at most two linear lines, and the square of an affine function, which may be 1. -/
  | product {l : Line V} (literals : List (Literal V)) (factors : List (Line V)) (g : (V → Bool) → ℝ) :
      factors.length ≤ 2 → (∀ p ∈ factors, p.Linear ∧ p.Serves l) → HasCubeDegreeLE g 1 →
      l.Is (fun x => (literals.map (literal · x)).prod * (factors.map (·.f x)).prod * g x ^ 2) → Infers Φ factors l
  /-- A nonnegative combination of any number of lines. -/
  | sum {l : Line V} (terms : List (ℝ × Line V)) : (∀ t ∈ terms, 0 ≤ t.1 ∧ t.2.Serves l) →
      l.Is (fun x => (terms.map fun t => t.1 * t.2.f x).sum) → Infers Φ (terms.map (·.2)) l
  /-- Any linear consequence of two linear lines, as in semantic cutting planes. -/
  | cut {l p q : Line V} : l.Linear → p.Linear → q.Linear → p.Serves l → q.Serves l →
      (∀ x ∈ l.points, 0 ≤ p.f x → 0 ≤ q.f x → 0 ≤ l.f x) → Infers Φ [p, q] l
  /-- A linear line that has been derived under both values of a variable. -/
  | branch {l p q : Line V} (v : V) : l.Linear → l.context v = none → p.IsCase l v false → q.IsCase l v true →
      Infers Φ [p, q] l

/-- The line `-1 ≥ 0`, in the empty context. -/
def contradiction : Line V := ⟨fun _ => none, fun _ => -1⟩

/-- A refutation in LS_bc. A line may be used any number of times, and the length is `lines.length`. -/
def Refutation (Φ : CNF V) (lines : List (Line V)) : Prop := Derivation (Infers Φ) lines ∧ contradiction ∈ lines

/-! ## Stronger rules

Each of these does to lines of any degree what LS_bc does only to linear ones. -/

/-- From `p ≥ c`, where the polynomial `p` has integer coefficients, infer `p ≥ ⌈c⌉`. -/
inductive RoundAny : List (Line V) → Line V → Prop
  | intro {premise l : Line V} (p : MvPolynomial V ℤ) (c : ℝ) : premise.Serves l →
      premise.Is (fun x => (MvPolynomial.eval (cubePoint x) p : ℤ) - c) →
      l.Is (fun x => (MvPolynomial.eval (cubePoint x) p : ℤ) - (⌈c⌉ : ℤ)) → RoundAny [premise] l

/-- Multiply any line by a literal. -/
inductive MultiplyAny : List (Line V) → Line V → Prop
  | intro {premise l : Line V} (w : Literal V) : premise.Serves l →
      l.Is (fun x => literal w x * premise.f x) → MultiplyAny [premise] l

/-- Conclude any line by branching. -/
inductive BranchAny : List (Line V) → Line V → Prop
  | intro {l p q : Line V} (v : V) : l.context v = none → p.IsCase l v false → q.IsCase l v true → BranchAny [p, q] l

/-- A refutation in LS_bc with one more rule. -/
def RefutationWith (rule : List (Line V) → Line V → Prop) (Φ : CNF V) (lines : List (Line V)) : Prop :=
  Derivation (fun premises l => Infers Φ premises l ∨ rule premises l) lines ∧ contradiction ∈ lines

/-! ## Counting only linear lines

Some authors let one step of LS or LS₊ pass from linear lines to a linear line, and do not count the products and squares
in between. -/

namespace LinearLines

/-- What one step may add up: nonnegative multiples of a linear premise, or of its product with a literal, and squares. -/
inductive Term (premises : List ((V → Bool) → ℝ)) : ((V → Bool) → ℝ) → Prop
  | product {p} (c : ℝ) (literals : List (Literal V)) : p ∈ premises → HasCubeDegreeLE p 1 → 0 ≤ c → literals.length ≤ 1 →
      Term premises fun x => c * (literals.map (literal · x)).prod * p x
  | square {g} : HasCubeDegreeLE g 1 → Term premises fun x => g x ^ 2

/-- The function `f` stands for the line `f ≥ 0`. -/
inductive Infers (Φ : CNF V) : List ((V → Bool) → ℝ) → ((V → Bool) → ℝ) → Prop
  | clause {C : Clause V} : C ∈ Φ → Infers Φ [] fun x => ∑ w ∈ C.toFinset, literal w x - 1
  | bound (w : Literal V) : Infers Φ [] (literal w)
  | lift {premises} (terms : List ((V → Bool) → ℝ)) : (∀ g ∈ terms, Term premises g) → HasCubeDegreeLE terms.sum 1 →
      Infers Φ premises terms.sum

def Refutation (Φ : CNF V) (lines : List ((V → Bool) → ℝ)) : Prop := Derivation (Infers Φ) lines ∧ (fun _ => -1) ∈ lines

end LinearLines

end LSLowerBound.BranchAndCut
