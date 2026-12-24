import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.Promise
import Shared.Complexity.Definitions.Satisfiability
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Definitions

The black-box hypothesis, the two assumptions under which it fails, and the tests that remove the promise.

Turing machines, oracle algorithms, circuits, the classes `P`, `BPP`, `P/poly` and `E`, and one-way functions come from the
shared library. There a natural number is written in unary, a bit is an element of `F2 = ZMod 2`, `Str n` is the type of `n`-bit
strings, `poly c n` is `n ^ c + c`, and a gate is any function of two bits.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography Filter

/-! ## Functions and circuits -/

/-- A Boolean function, on any number of inputs. -/
structure BoolFun where
  inputs : ℕ
  eval : Str inputs → F2

/-- The value of a function on the beginning of a string. Missing bits count as zeros. -/
def BoolFun.onString (h : BoolFun) (x : List F2) : F2 := h.eval fun i => x.getD i 0

/-- The description of a circuit with one output: the number of inputs, the number of gates, and the gates. -/
abbrev BoolCircuit : Type := Σ n, Netlist (Fin n) Unit

/-- The function `[C]` that a circuit computes. -/
def BoolCircuit.fn (C : BoolCircuit) : BoolFun := ⟨C.1, fun x => C.2.run x ()⟩

/-- The size `|C|` is the total number of inputs, gates and outputs. -/
def BoolCircuit.size (C : BoolCircuit) : ℕ := C.1 + C.2.1 + 1

/-- The function has a circuit of size at most `s`. -/
def BoolFun.HasSize (h : BoolFun) (s : ℕ) : Prop := ∃ C : BoolCircuit, C.fn = h ∧ C.size ≤ s

/-! ## The hypothesis -/

/-- A language of circuits is semantic if membership depends only on the function that is computed. -/
def IsSemantic (L : Set BoolCircuit) : Prop := ∀ C C' : BoolCircuit, C.fn = C'.fn → (C ∈ L ↔ C' ∈ L)

/-- `L` has an efficient black-box algorithm. This is a polynomial-time algorithm that is given the number of inputs of a
circuit `C` and the size of `C`, both in unary, and polynomially many fair coins, and has an oracle for `[C]`. For every `C`, it says
correctly whether `C ∈ L` with probability greater than `2 / 3`. -/
def HasBlackBoxAlgorithm (L : Set BoolCircuit) : Prop :=
  ∃ (S : OracleAlgorithm (ℕ × ℕ × List Bool) (List F2) F2 Bool) (c : ℕ), S.IsPolyTime ∧
    ∀ C : BoolCircuit, 2 / 3 < coinProb (poly c C.size) fun coins =>
      S.run C.fn.onString (C.fn.inputs, C.size, coins) = true ↔ C ∈ L

/-- The same with advice of polynomial length, which may depend on the number of inputs and on the size. -/
def HasBlackBoxAlgorithmWithAdvice (L : Set BoolCircuit) : Prop :=
  ∃ (S : OracleAlgorithm (ℕ × ℕ × List Bool × List Bool) (List F2) F2 Bool) (c : ℕ) (advice : ℕ → ℕ → List Bool),
    S.IsPolyTime ∧ (∃ d, ∀ n s, (advice n s).length ≤ poly d (n + s)) ∧
    ∀ C : BoolCircuit, 2 / 3 < coinProb (poly c C.size) fun coins =>
      S.run C.fn.onString (C.fn.inputs, C.size, advice C.fn.inputs C.size, coins) = true ↔ C ∈ L

/-- **The black-box hypothesis** (Barak et al., Conjecture 5.1): every semantic language in `BPP` has an efficient black-box
algorithm. We ask this only for circuits with one output, and tell the algorithm the number of inputs. Both make the hypothesis
weaker, and so harder to refute. Barak et al. take `|C|` to be the length of the description, which comes to the same
(`hasBlackBoxAlgorithm_iff_codeLength`). -/
def Hypothesis : Prop := ∀ L : Set BoolCircuit, IsSemantic L → language L ∈ BPP → HasBlackBoxAlgorithm L

/-! ## The assumptions -/

/-- Some polynomial-time function is one-way against probabilistic polynomial-time algorithms. (Against circuits of polynomial
size, this is the library's `OneWayFunctionExists Polynomially`.) -/
def OneWayFunctionsExist : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)), Efficient f ∧ UniformlyOneWay (a := fun n => n) f

/-- Some language that is decidable in time `2 ^ O(n)` requires circuits of size `2 ^ (c n)` at all large lengths. -/
def ERequiresExponentialCircuits : Prop :=
  ∃ L ∈ E, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InSize .binary (atLength L n) s → (2 : ℝ) ^ (c * n) ≤ s

/-- There is a length-preserving polynomial-time function that, for all large `n`, no circuit of size `2 ^ (c n)` inverts with
probability greater than `2 ^ (-c n)`. -/
def ExponentiallyHardOneWayFunctionExists : Prop :=
  ∃ G : ∀ n, Str n → Str n, Efficient G ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, OneWay (G n) ⌊(2 : ℝ) ^ (c * n)⌋₊ ((2 : ℝ) ^ (-(c * n)))

/-! ## Counting only queries (Section 6) -/

/-- The circuits whose function has a given property. -/
def circuitsWith (property : Set BoolFun) : Set BoolCircuit := {C | C.fn ∈ property}

/-- For Mathlib's notion of computability, the two bits have the numbers 0 and 1. -/
instance : Primcodable F2 := inferInstanceAs (Primcodable (Fin 2))

/-- A deterministic algorithm with unlimited time decides the property in `poly(s)` queries, when it is given the number of inputs
of its oracle and a bound `s` on the circuit size. -/
def DecidableInFewQueries (property : Set BoolFun) : Prop :=
  ∃ (S : OracleAlgorithm (ℕ × ℕ) (List F2) F2 Bool) (c : ℕ), (∀ n s, S.rounds (n, s) = poly c s) ∧
    Computable₂ S.query ∧ Computable₂ S.output ∧
    ∀ (h : BoolFun) (s : ℕ), h.HasSize s → (S.run h.onString (h.inputs, s) = true ↔ h ∈ property)

/-- The function `h` with its value at `x` flipped. -/
def BoolFun.flip (h : BoolFun) (x : Str h.inputs) : BoolFun := ⟨h.inputs, Function.update h.eval x (h.eval x + 1)⟩

/-- The number of points at which flipping the value of `h` changes whether it has the property. -/
def sensitivity (property : Set BoolFun) (h : BoolFun) : ℕ := Nat.card {x // ¬(h.flip x ∈ property ↔ h ∈ property)}

/-! ## The tests (Section 3) -/

/-- The acceptance probability `μ(g)`. -/
def BoolFun.acceptance (g : BoolFun) : ℝ := (unif (Str g.inputs)).pr fun x => g.eval x = 1

/-- The average of `g` over the beginnings of the strings in a list. -/
def BoolFun.averageOn (g : BoolFun) (A : List (List F2)) : ℝ := (A.countP fun x => g.onString x = 1) / A.length

/-- **Definition 3.1.** The `j`-th set is a list of `2 ^ O(j)` strings of length `2 ^ j`. It measures the acceptance probability
of every circuit of size `2 ^ j` to within `2 ^ (-j)`. -/
structure DiscrepancySets where
  set : ℕ → List (List F2)
  nonempty : ∀ j, set j ≠ []
  length_eq : ∀ j, ∀ x ∈ set j, x.length = 2 ^ j
  small : ∃ c, ∀ j, (set j).length ≤ 2 ^ (c * (j + 1))
  accurate : ∀ (j : ℕ) (g : BoolFun), g.HasSize (2 ^ j) → |g.averageOn (set j) - g.acceptance| ≤ 1 / 2 ^ j

namespace DiscrepancySets

/-- The `j`-th set can be computed in time `2 ^ O(j)`. -/
def IsExplicit (A : DiscrepancySets) : Prop := PolyTimeIn (fun j => 2 ^ j) A.set

/-- The test `j` is one that `g` has to take (`j ≥ j₀` in the paper): its strings are long enough, and its threshold is not
negative. -/
def Applies (θ : ℝ) (g : BoolFun) (j : ℕ) : Prop := g.inputs ≤ 2 ^ j ∧ 3 / θ ≤ 2 ^ j

/-- `g` passes the test `j`. The thresholds rise with `j`, and level off at `θ`. -/
def Passes (A : DiscrepancySets) (θ : ℝ) (g : BoolFun) (j : ℕ) : Prop := g.averageOn (A.set j) ≤ θ - 3 / 2 ^ j

/-- **Definition 3.3.** The set `Z_θ` of the functions that pass all of their infinitely many tests. -/
def nearlyZero (A : DiscrepancySets) (θ : ℝ) : Set BoolFun := {g | ∀ j, Applies θ g j → A.Passes θ g j}

end DiscrepancySets

end BlackBoxHypothesis
