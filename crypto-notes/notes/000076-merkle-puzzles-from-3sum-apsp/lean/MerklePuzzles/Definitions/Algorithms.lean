import Shared.Cryptography.Definitions.Algorithms
import Shared.Complexity.Definitions.WordMachine

/-!
# Circuits and programs

A polynomial gap depends on the model of computation, so every theorem is stated for two models: Boolean circuits with
gates of fan-in two, and programs for the word RAM. Both come from the shared library. A circuit tosses fair coins, and
a program draws a uniform word in one step.

A randomized algorithm from `X` to `Y` is described by the distribution of its output on each input, which is a function
`X → Law Y`. Inputs and outputs are written as strings of bits.
-/

noncomputable section
namespace MerklePuzzles
open Complexity Cryptography Filter

/-! ## How inputs and outputs are written -/

abbrev BitString (m : ℕ) : Type := Fin m → Bool

/-- The integers of absolute value at most `W`. -/
abbrev Bounded (W : ℕ) : Type := {z : ℤ // |z| ≤ W}

/-- The elements of a type are written as strings of bits, all of the same length. -/
class Written (X : Type) where
  length : ℕ
  write : X → Vector Bool length

export Written (write)

variable {X Y : Type} [Written X] [Written Y]

instance : Written Unit := ⟨0, fun _ => #v[]⟩
instance : Written Bool := ⟨1, fun b => #v[b]⟩
instance : Written (X × Y) := ⟨_, fun p => write p.1 ++ write p.2⟩
instance {m : ℕ} : Written (Fin m → X) := ⟨_, fun x => (Vector.ofFn fun i => write (x i)).flatten⟩

/-- An absent value is a string of zeros, and a value that is present follows a one. -/
instance : Written (Option X) := ⟨1 + Written.length X, fun
  | none => .replicate _ false
  | some x => #v[true] ++ write x⟩

/-- An integer `z` of absolute value at most `W` is written as `z + W` in binary. -/
instance {W : ℕ} : Written (Bounded W) := ⟨(2 * W).size, fun z => .ofFn fun i => (z.val + W).toNat.testBit i⟩

/-- The input or output wires of a circuit. -/
def wires (x : X) : BitString (Written.length X) := fun i => (write x)[i]

/-- The input or output of a program, one bit to a word. -/
def cells (x : X) : List ℕ := (write x).toList.map Bool.toNat

/-! ## Cost -/

/-- A circuit with at most `S` gates and at most `S` coins carries out `A`. -/
def InSize (A : X → Law Y) (S : ℝ) : Prop :=
  ∃ C, HasRandomCirc C ⌊S⌋₊ ∧ ∀ x, C (wires x) = (A x).map wires

/-! Costs will be powers of a *scale* `n N`, where `N` is the length parameter of the problem. The scale is `N` itself
for sums and graphs, and `2 ^ N` for cuts. A program receives `N` and `n N` with its input, so its words have
`O(log (n N))` bits, which is logarithmic in its running time. -/

variable (n : ℕ → ℕ) {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)]

/-- One program carries out `A N` for all large `N`, and always halts within `T N` steps. -/
def InTime (A : ∀ N, X N → Law (Y N)) (T : ℕ → ℝ) : Prop :=
  ∃ machine : WordRAM.Machine, ∀ᶠ N in atTop, ∀ x,
    machine.OutputsLaw (N :: n N :: cells x) ((A N x).map cells) ⌊T N⌋₊

/-- What is asked of an honest party: it is a program of time `M`, and also a family of circuits of size `M`. -/
def Explicit (A : ∀ N, X N → Law (Y N)) (M : ℕ → ℝ) : Prop :=
  InTime n A M ∧ ∀ᶠ N in atTop, InSize (A N) (M N)

end MerklePuzzles
