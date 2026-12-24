import SatTimeSpace.Definitions.RAM
import Shared.LinearAlgebra.Definitions.Growth
/-!
# Local reductions and complexity classes (Sections 6.1 and 6.2)
-/
namespace SatTimeSpace

/-! ## Local reductions -/

/-- On the input `x` and the argument `a`, the program halts with `v` in register 0, and its time and
space are at most `T`. -/
def RAM.Returns (P : List Instruction) (x : List Bool) (a v T : ℕ) : Prop :=
  (∃ b, P[(run P x a T).pc]? = some (.halt b)) ∧ (run P x a T).reg 0 = v ∧
    ∀ t ≤ T, (run P x a t).InSpace T

/-- On all long instances, `f` reduces `A` to `B` and changes the length by at most a polylogarithmic
factor. One RAM computes the length of the output, and another any given bit of it, in
polylogarithmic time and space. -/
def ReducesLocally (A B : Problem) : Prop :=
  ∃ (f : List Bool → List Bool) (length bit : List RAM.Instruction) (polylog : ℕ → ℕ) (n₀ : ℕ),
    Shared.PolylogBounded polylog ∧ ∀ x b, A x b → n₀ ≤ x.length → B (f x) b ∧
      x.length ≤ (f x).length * polylog x.length ∧ (f x).length ≤ x.length * polylog x.length ∧
      RAM.Returns length x 0 (f x).length (polylog x.length) ∧
      ∀ i (h : i < (f x).length), RAM.Returns bit x i (f x)[i].toNat (polylog x.length)

/-! ## Classes -/

namespace RAM

/-- A nondeterministic RAM may also store a guessed bit. -/
inductive Nondeterministic where
  | ordinary (i : Instruction)
  | guess (dst : Operand)

/-- The computation path on which a guess at step `t` gives `guesses t`. -/
def path (P : List Nondeterministic) (x : List Bool) (guesses : ℕ → Bool) : ℕ → Config
  | 0 => .initial 0
  | t + 1 =>
    let C := path P x guesses t
    match P[C.pc]? with
    | some (.ordinary i) => i.exec x C
    | some (.guess dst) => C.put dst (guesses t).toNat
    | none => C

/-- The path halts with the answer `b` within `t` steps. -/
def PathAnswers (P : List Nondeterministic) (x : List Bool) (guesses : ℕ → Bool) (b : Bool) (t : ℕ) :
    Prop :=
  P[(path P x guesses t).pc]? = some (.ordinary (.halt b))

end RAM

open RAM in
/-- The languages accepted by a nondeterministic RAM all of whose paths halt in time O(T(n)) and use
words of O(log n) bits. -/
def NTIME (T : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (P : List Nondeterministic) (κ : ℕ), ∀ x,
    (∀ guesses, ∃ b, PathAnswers P x guesses b (κ * T x.length + κ)) ∧
    (∀ guesses t r, (path P x guesses t).reg r < (x.length + 2) ^ κ) ∧
    (x ∈ L ↔ ∃ guesses t, PathAnswers P x guesses true t)}

/-- The languages decided by a RAM in time `T n` and space `s n`. -/
def DTISP (T s : ℕ → ℝ) : Set (Language Bool) :=
  {L | RAM.Solves (fun x b => b = true ↔ x ∈ L) T s}

end SatTimeSpace
