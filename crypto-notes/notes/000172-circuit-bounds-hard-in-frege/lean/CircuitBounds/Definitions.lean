import Shared.LinearAlgebra.Definitions.Growth
import Shared.ProofSystems.Algebraic
import Shared.ProofSystems.FregeComplete
import Shared.ProofSystems.FregeDepth
import Shared.ProofSystems.Resolution
/-!
# The circuit lower bound formula

The CNF Circuit_s(f) of Definition 9.1 says that some circuit with `s` gates computes the function `f` of `n` bits. To prove
a circuit lower bound is to refute it. The proof systems are those of `Shared.ProofSystems`, where a CNF is a list of clauses
and the literal `(v, b)` says that the variable `v` has the value `b`.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems
variable {V : Type} {n s : ℕ}

/-! ## Writing conditions as clauses -/

/-- The conjunction of a family of CNFs. -/
def forAll {I : Type} [Fintype I] (Φ : I → CNF V) : CNF V := Finset.univ.toList.flatMap Φ

/-- If the variable `z` is true, then `Φ` holds. -/
def whenever (z : V) (Φ : CNF V) : CNF V := Φ.map ((z, false) :: ·)

/-- One of the variables is true, and no two are. -/
def exactlyOne [DecidableEq V] (zs : List V) : CNF V :=
  zs.map (·, true) :: zs.flatMap fun z => (zs.filter (· ≠ z)).map fun z' => [(z, false), (z', false)]

/-- The type of a gate. A gate of type `not` ignores its second argument. -/
inductive Op | not | and | or
  deriving DecidableEq

def Op.all : List Op := [.not, .and, .or]

/-- The clauses of `y = op(a, b)`. -/
def gateClauses (y a b : V) : Op → CNF V
  | .not => [[(y, true), (a, true)], [(y, false), (a, false)]]
  | .and => [[(y, false), (a, true)], [(y, false), (b, true)], [(y, true), (a, false), (b, false)]]
  | .or => [[(y, true), (a, false)], [(y, true), (b, false)], [(y, false), (a, true), (b, true)]]

/-! ## The formula -/

abbrev Input (n : ℕ) := Fin n → Bool

/-- The nodes of a circuit with `n` inputs and `s` gates. -/
inductive Node (n s : ℕ)
  | const (b : Bool)
  | input (j : Fin n)
  | gate (g : Fin s)
  deriving DecidableEq

/-- A gate may read a constant, an input bit or an earlier gate. -/
def nodesBefore (n : ℕ) (g : Fin s) : List (Node n s) :=
  [.const false, .const true] ++ (List.finRange n).map .input ++ ((List.finRange s).filter (· < g)).map .gate

inductive Var (n s : ℕ)
  /-- The gate `g` has the type `op`. -/
  | type (g : Fin s) (op : Op)
  /-- The argument `i` of `g` is the node `a`. Unless `a` comes before `g`, this variable is in no clause. -/
  | wire (g : Fin s) (i : Fin 2) (a : Node n s)
  /-- The value of that argument on the input `α`. -/
  | arg (α : Input n) (g : Fin s) (i : Fin 2)
  /-- The value of `g` on the input `α`. -/
  | val (α : Input n) (g : Fin s)
  deriving DecidableEq

/-- The variable `y` equals the value of a node on the input `α`. -/
def equalsNode (y : Var n s) (α : Input n) : Node n s → CNF (Var n s)
  | .const b => [[(y, b)]]
  | .input j => [[(y, α j)]]
  | .gate a => [[(y, true), (.val α a, false)], [(y, false), (.val α a, true)]]

/-- **The formula Circuit_s(f).** -/
def circuitFormula (s : ℕ) (f : Input n → Bool) : CNF (Var n s) := forAll fun g : Fin s =>
  -- (a) The gate has exactly one type, and each of its arguments is exactly one node.
  exactlyOne (Op.all.map (.type g)) ++
  (forAll fun i => exactlyOne ((nodesBefore n g).map (.wire g i))) ++
  forAll fun α : Input n =>
    -- (b) An argument has the value of its node.
    (forAll fun i => (nodesBefore n g).flatMap fun a => whenever (.wire g i a) (equalsNode (.arg α g i) α a)) ++
    -- (c) The gate applies its operation to its arguments.
    (Op.all.flatMap fun op => whenever (.type g op) (gateClauses (.val α g) (.arg α g 0) (.arg α g 1) op)) ++
    -- (d) The last gate has the value f(α).
    if g.val + 1 = s then [[(.val α g, f α)]] else []

/-- The same formula as a 4-CNF (Remark 9.5). Its wide clauses are split by extension variables: `(g, i, j)` says that the
argument `i` of `g` is one of the first `j` nodes. -/
def splitFormula (s : ℕ) (f : Input n → Bool) : CNF (Var n s ⊕ Fin s × Fin 2 × ℕ) :=
  ((circuitFormula s f).filter (·.length ≤ 4)).map (List.map fun l => (.inl l.1, l.2)) ++
  forAll fun g : Fin s => forAll fun i : Fin 2 =>
    [[(.inr (g, i, 0), false)], [(.inr (g, i, (nodesBefore n g).length), true)]] ++
    forAll fun j : Fin (nodesBefore n g).length =>
      gateClauses (.inr (g, i, j + 1)) (.inr (g, i, j)) (.inl (.wire g i (nodesBefore n g)[j])) .or

/-! ## The size of proofs -/

variable [DecidableEq V]

/-- Every depth-`d` refutation of `Φ` in the Frege system `F` has at least `S` distinct subformulas, and hence at least `S`
symbols. -/
def NeedsFregeSize (F : Frege.System) (d : ℕ) (Φ : CNF V) (S : ℝ) : Prop :=
  ∀ lines, F.Refutation Φ lines → (∀ A ∈ lines, A.depth ≤ d) → S ≤ Frege.distinctSubformulas lines

/-- The same for the refutations that keep to the connectives in `basis`, with all symbols counted. This asks for less. -/
def NeedsFregeSymbols (F : Frege.System) (basis : List Frege.Connective) (d : ℕ) (Φ : CNF V) (S : ℝ) : Prop :=
  ∀ lines, F.Refutation Φ lines → (∀ A ∈ lines, A.Over basis ∧ A.depth ≤ d) → S ≤ Frege.proofSize lines

/-- Every refutation of `Φ` has at least `S` monomials in sum-of-squares and in polynomial calculus resolution over any field,
and at least `S` clauses in resolution. -/
structure NeedsAlgebraicSize (Φ : CNF V) (S : ℝ) : Prop where
  sumOfSquares : ∀ R : SumOfSquares Φ, S ≤ R.size
  polynomialCalculus : ∀ (K : Type) [Field K] lines,
    PolynomialCalculus.Refutation (Φ.twinEquations K) lines → S ≤ monomialCount lines
  resolution : ∀ lines, Resolution.Refutation Φ lines → S ≤ lines.length

/-- Every tautology in ¬, ∨ and 0 has a proof of polynomial size, with no limit on depth. Cook and Reckhow asked whether any
Frege system with these connectives has this property, and the question is open. -/
def PolynomiallyBounded (F : Frege.System) : Prop :=
  ∃ a : ℕ, ∀ A : Frege.Formula ℕ, A.Over [.not, .or, .const false] → A.Tautology →
    ∃ lines, F.Proof A lines ∧ Frege.proofSize lines ≤ A.size ^ a + a

/-- The factor log² x · log log x, with logarithms to the base 2. -/
def Λ (x : ℝ) : ℝ := Real.logb 2 x ^ 2 * Real.logb 2 (Real.logb 2 x)

end CircuitBounds
