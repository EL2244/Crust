import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.Promise
import Shared.Algebra.MvPolynomial.Defs

/-!
# Classes with an oracle, and low-degree extensions of an oracle

Only the statements on algebrization (Section 11 of the paper) use this file. `PWith {O}` is the shared library's
polynomial time with the oracle `O`.
-/

noncomputable section

namespace MALowerBound

open Complexity Filter

/-! ## Verifiers and circuits -/

/-- NP with the oracle `O`. -/
def NPWith (O : Lang) : Set Lang := withWitness (PWith {O})

/-- MA with the oracle `O`. -/
def MAWith (O : Lang) : Set Lang := {L | ∃ V ∈ PWith {O}, ∃ c, ∀ x,
  let accept (w : List Bool) := coinProb (poly c x.length) fun r => encode (x, w, r) ∈ V
  (x ∈ L → ∃ w, w.length ≤ poly c x.length ∧ 2 / 3 ≤ accept w) ∧ (x ∉ L → ∀ w, accept w ≤ 1 / 3)}

open Classical in
/-- All gates of two inputs, and the gates that ask `A` about a string of at most `s` bits. -/
def gatesWith (A : Lang) (s : ℕ) : GateSet := .oracle (fun x => decide (x ∈ A)) s

/-- The languages with circuits of `s n` gates, among which may be `A`-gates of fan-in at most `s n`. (The paper charges
an `A`-gate for each of its wires. Its class is contained in this one, and has the same union over all polynomials.) -/
def SIZEWith (A : Lang) (s : ℕ → ℕ) : Set Lang := {L | ∀ᶠ n in atTop, InSize (gatesWith A (s n)) (atLength L n) (s n)}

/-- P/poly with the oracle `A`. -/
def PPolyWith (A : Lang) : Set Lang := {L | ∃ c : ℕ, L ∈ SIZEWith A fun n => n ^ c}

/-! ## Space -/

/-- An oracle Turing machine. It writes its questions on the output tape. -/
structure OracleMachine extends TuringMachine where
  /-- Which states are query states, and for each of them, the next state as a function of the answer. -/
  query : Fin states → Option (Bool → Fin states)

open Classical in
/-- One step on the input `x`. In a query state the machine learns whether its question is in `A`, and the question is
erased. In any other state it takes an ordinary step. -/
def OracleMachine.stepWith (M : OracleMachine) (A : Lang) (x : List Bool) (c : M.Config) : M.Config :=
  match c.state.bind M.query with
  | some next => { c with state := some (next (decide (c.output ∈ A))), output := [] }
  | none => M.step x c

/-- The configuration after `t` steps. -/
def OracleMachine.runWith (M : OracleMachine) (A : Lang) (x : List Bool) (t : ℕ) : M.Config :=
  (M.stepWith A x)^[t] (M.run x 0)

open Classical in
/-- Space `O(S(n))` with the oracle `A`. The bound includes the query tape. -/
def DSPACEWith (A : Lang) (S : ℕ → ℕ) : Set Lang := {L | ∃ (M : OracleMachine) (c : ℕ), ∀ x,
  (∃ t, (M.runWith A x t).state = none ∧ (M.runWith A x t).output = [decide (x ∈ L)]) ∧
  ∀ t, (M.runWith A x t).output.length ≤ c * S x.length + c ∧
    ∀ k, ((M.runWith A x t).head k).natAbs ≤ c * S x.length + c}

/-- PSPACE with the oracle `A` and with questions of polynomial length, `PSPACE^{A[poly]}`. -/
def PSPACEWith (A : Lang) : Set Lang := {L | ∃ c : ℕ, L ∈ DSPACEWith A fun n => n ^ c}

/-! ## Low-degree extensions -/

/-- A way to write down the finite fields of characteristic two, such as the polynomial bases of Section 6.2.
The elements of `𝔽 κ` are the strings of `κ + 1` bits, addition is the bitwise sum, and multiplication takes time
polynomial in the size of the field. -/
structure BinaryFields where
  field : ℕ → Type
  [isField : ∀ κ, Field (field κ)]
  bits {κ : ℕ} : field κ ≃ (Fin (κ + 1) → Bool)
  bits_add {κ : ℕ} (a b : field κ) (i : Fin (κ + 1)) : bits (a + b) i = (bits a i ^^ bits b i)
  fast_mul : PolyTimeIn (fun p => 2 ^ p.1) fun p : Σ κ, (Fin (κ + 1) → Bool) × (Fin (κ + 1) → Bool) =>
    bits (bits.symm p.2.1 * bits.symm p.2.2)

instance : CoeFun BinaryFields fun _ => ℕ → Type := ⟨BinaryFields.field⟩
attribute [instance] BinaryFields.isField
instance (𝔽 : BinaryFields) (κ : ℕ) : Coded (𝔽 κ) := .comap 𝔽.bits 𝔽.bits.injective

open Classical in
/-- A low-degree extension of the oracle `A`: for each field and each number `j` of variables, a polynomial that agrees
with `A` on `{0, 1} ^ j`. One constant bounds all individual degrees. -/
structure LowDegreeExtension (𝔽 : BinaryFields) (A : Lang) where
  polynomial : ∀ κ j, MvPolynomial (Fin j) (𝔽 κ)
  agrees : ∀ κ j (x : Fin j → Bool), MvPolynomial.eval (cubePoint x) (polynomial κ j) = if List.ofFn x ∈ A then 1 else 0
  degree : ∃ c, ∀ κ j i, (polynomial κ j).degreeOf i ≤ c

/-- The extension as an oracle. A question names a field, a point and one bit of the value there. -/
def LowDegreeExtension.oracle {𝔽 : BinaryFields} {A : Lang} (Ã : LowDegreeExtension 𝔽 A) : Lang :=
  language {q : Σ κ j, (Fin j → 𝔽 κ) × Fin (κ + 1) |
    let ⟨κ, j, point, i⟩ := q
    𝔽.bits (MvPolynomial.eval point (Ã.polynomial κ j)) i = true}

end MALowerBound
