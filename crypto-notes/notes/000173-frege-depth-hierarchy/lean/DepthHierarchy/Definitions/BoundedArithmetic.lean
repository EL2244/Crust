import Mathlib
import Shared.Complexity.Definitions.DecisionTree
/-!
# Buss's theories Tⁱ₂(α), and their search problems

These are first-order theories in Mathlib's sense. The language is Buss's original one, with a predicate `α` for the oracle.

The variables of a formula are written `&0`, `&1`, …, and a quantifier binds the last of them. `liftAt 1 n` makes room for a new
variable at position `n`.
-/
namespace DepthHierarchy.Arithmetic
open FirstOrder Language Complexity
variable {n : ℕ}

/-! ## The language -/

/-- The symbols 0, Sx, ⌊x/2⌋, |x|, x + y, x · y and x # y, by their number of arguments. -/
inductive FunctionSymbol : ℕ → Type
  | zero : FunctionSymbol 0
  | succ : FunctionSymbol 1
  | half : FunctionSymbol 1
  | len : FunctionSymbol 1
  | add : FunctionSymbol 2
  | mul : FunctionSymbol 2
  | smash : FunctionSymbol 2

/-- The symbols α(x) and x ≤ y. -/
inductive RelationSymbol : ℕ → Type
  | oracle : RelationSymbol 1
  | le : RelationSymbol 2

abbrev language : Language := ⟨FunctionSymbol, RelationSymbol⟩

instance : language.IsOrdered := ⟨.le⟩

/-- Terms in `n` variables. -/
abbrev Term (n : ℕ) := language.Term (Empty ⊕ Fin n)

/-- First-order formulas in `n` variables. In spite of Mathlib's name for them, their quantifiers need not be bounded. -/
abbrev Formula (n : ℕ) := language.BoundedFormula Empty n

def Term.S : Term n → Term n := Functions.apply₁ .succ
def Term.half : Term n → Term n := Functions.apply₁ .half
def Term.len : Term n → Term n := Functions.apply₁ .len
def Term.smash : Term n → Term n → Term n := Functions.apply₂ .smash
instance : Add (Term n) := ⟨Functions.apply₂ .add⟩
instance : Mul (Term n) := ⟨Functions.apply₂ .mul⟩
instance : Zero (Term n) := ⟨Constants.term .zero⟩
instance : One (Term n) := ⟨.S 0⟩
instance : OfNat (Term n) 2 := ⟨.S 1⟩

/-- The natural numbers with the oracle `α`. Here |x| is the number of binary digits of x. -/
abbrev standard (α : ℕ → Prop) : language.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, x => x 0 + 1
    | .half, x => x 0 / 2
    | .len, x => (x 0).size
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .smash, x => 2 ^ ((x 0).size * (x 1).size)
  RelMap
    | .oracle, x => α (x 0)
    | .le, x => x 0 ≤ x 1

/-- The formula is true in the natural numbers with the oracle `α`, when its variables have the values `v`. -/
def Holds (α : ℕ → Prop) (φ : Formula n) (v : Fin n → ℕ) : Prop :=
  letI := standard α
  φ.Realize Empty.elim v

/-! ## The classes Σᵇᵢ(α) and Πᵇᵢ(α) -/

/-- The formula ∀ x ≤ t, φ(x). -/
def allLE (t : Term n) (φ : Formula (n + 1)) : Formula n := ∀' ((&(Fin.last n)).le (t.liftAt 1 n) ⟹ φ)

/-- `InClass i true` is Σᵇᵢ(α), and `InClass i false` is Πᵇᵢ(α). They count the alternations of bounded quantifiers, and ignore the
sharply bounded ones, ∀ x ≤ |t|. As everywhere in Mathlib, ¬, ∧ and ∨ are expressed by means of ⊥ and →. We write ∃ x ≤ t, φ
as ¬∀ x ≤ t, ¬φ. -/
inductive InClass : ℕ → Bool → {n : ℕ} → Formula n → Prop
  | bot {i p n} : InClass i p (⊥ : Formula n)
  | atomic {i p n} {φ : Formula n} : φ.IsAtomic → InClass i p φ
  | imp {i p n} {φ ψ : Formula n} : InClass i (!p) φ → InClass i p ψ → InClass i p (φ ⟹ ψ)
  | sharp {i p n} (t : Term n) {φ} : InClass i p φ → InClass i p (allLE t.len φ)
  | all {i n} (t : Term n) {φ} : InClass (i + 1) false φ → InClass (i + 1) false (allLE t φ)
  | up {i p p' n} {φ : Formula n} : InClass i p φ → InClass (i + 1) p' φ

abbrev IsSigma (i : ℕ) (φ : Formula n) : Prop := InClass i true φ

/-! ## The theories -/

section
open Arithmetic.Term
-- Mathlib's atomic formulas. They bind less tightly than + and ·, and than ⊓ and ⊔ ("and" and "or"). Then come ⟹ and ⇔.
local infix:64 " ≐ " => Language.Term.bdEqual
local infix:64 " ≦ " => Language.Term.le

/-- The 32 axioms BASIC, in Buss's order. -/
def basic : List (Formula 4) :=
  let x : Term 4 := &0; let y : Term 4 := &1; let z : Term 4 := &2; let u : Term 4 := &3
  [ y ≦ x ⟹ y ≦ S x,
    ∼(x ≐ S x),
    0 ≦ x,
    (x ≦ y) ⊓ ∼(x ≐ y) ⇔ S x ≦ y,
    ∼(x ≐ 0) ⟹ ∼(2 * x ≐ 0),
    (y ≦ x) ⊔ (x ≦ y),
    (x ≦ y) ⊓ (y ≦ x) ⟹ x ≐ y,
    (x ≦ y) ⊓ (y ≦ z) ⟹ x ≦ z,
    len 0 ≐ 0,
    ∼(x ≐ 0) ⟹ (len (2 * x) ≐ S (len x)) ⊓ (len (S (2 * x)) ≐ S (len x)),
    len 1 ≐ 1,
    x ≦ y ⟹ len x ≦ len y,
    len (smash x y) ≐ S (len x * len y),
    smash 0 y ≐ 1,
    ∼(x ≐ 0) ⟹ (smash 1 (2 * x) ≐ 2 * smash 1 x) ⊓ (smash 1 (S (2 * x)) ≐ 2 * smash 1 x),
    smash x y ≐ smash y x,
    len x ≐ len y ⟹ smash x z ≐ smash y z,
    len x ≐ len z + len u ⟹ smash x y ≐ smash z y * smash u y,
    x ≦ x + y,
    (x ≦ y) ⊓ ∼(x ≐ y) ⟹ (S (2 * x) ≦ 2 * y) ⊓ ∼(S (2 * x) ≐ 2 * y),
    x + y ≐ y + x,
    x + 0 ≐ x,
    x + S y ≐ S (x + y),
    x + y + z ≐ x + (y + z),
    x + y ≦ x + z ⇔ y ≦ z,
    x * 0 ≐ 0,
    x * S y ≐ x * y + x,
    x * y ≐ y * x,
    x * (y + z) ≐ x * y + x * z,
    1 ≦ x ⟹ (x * y ≦ x * z ⇔ y ≦ z),
    ∼(x ≐ 0) ⟹ len x ≐ S (len (half x)),
    x ≐ half y ⇔ (2 * x ≐ y) ⊔ (S (2 * x) ≐ y) ]

/-- The formula φ(t), written as ∀ x, x = t → φ(x). -/
def plugIn (φ : Formula (n + 1)) (t : Term n) : Formula n := ∀' (&(Fin.last n) ≐ t.liftAt 1 n ⟹ φ)

/-- The formula φ(0) → (∀ x, φ(x) → φ(Sx)) → ∀ x, φ(x). The other variables of φ are parameters. -/
def inductionAxiom (φ : Formula (n + 1)) : Formula n :=
  plugIn φ 0 ⟹ ∀' (φ ⟹ plugIn (φ.liftAt 1 n) (S &(Fin.last n))) ⟹ ∀' φ

end

/-- The theory Tⁱ₂(α) consists of the universal closures of BASIC and of the induction axioms for Σᵇᵢ(α) formulas. -/
def T₂ (i : ℕ) : language.Theory :=
  {BoundedFormula.alls φ | φ ∈ basic} ∪ {(inductionAxiom φ).alls | (n : ℕ) (φ : Formula (n + 1)) (_ : IsSigma i φ)}

/-! ## Search problems -/

/-- A formula `Q(b, y)` defines a search problem: given `b` and the oracle, find `y`. Tⁱ₂(α) proves it total if it proves
`∀ b, ∃ y, Q(b, y)`. -/
def ProvesTotal (i : ℕ) (Q : Formula 2) : Prop := T₂ i ⊨ᵇ ∀' ∃' Q

/-- On the input `a`, every solution is at most `a^O(1)`, and a constant number of queries tell whether a number is a solution. -/
def EasyToCheck (P : Formula 2) : Prop :=
  ∃ c : ℕ, ∀ a y : ℕ, (∀ α, Holds α P ![a, y] → y ≤ (a + 2) ^ c) ∧ HasDecisionTree (fun α => Holds (fun v => α v) P ![a, y]) c

/-- A decision tree reduction of complexity `k` from the problem `P`, on the input `a`, to the problem `Q`. Shallow trees that
query the oracle of `P` compute an input for `Q` and each bit of its oracle, and turn each solution of `Q` into a solution of `P`.
Definition 17.4 is the case of a constant input. Nothing has to be computable from `a`. -/
structure Reduction (P : Formula 2) (a : ℕ) (Q : Formula 2) (k : ℕ) where
  input : (ℕ → Bool) → ℕ
  oracle : ℕ → (ℕ → Bool) → Bool
  solution : ℕ → (ℕ → Bool) → ℕ
  input_short : ∀ α, (input α).size ≤ k
  input_shallow : HasDecisionTree input k
  oracle_shallow : ∀ v, HasDecisionTree (oracle v) k
  solution_shallow : ∀ y, HasDecisionTree (solution y) k
  correct : ∀ (α : ℕ → Bool) (y : ℕ), Holds (fun v => oracle v α) Q ![input α, y] → Holds (fun v => α v) P ![a, solution y α]

end DepthHierarchy.Arithmetic
