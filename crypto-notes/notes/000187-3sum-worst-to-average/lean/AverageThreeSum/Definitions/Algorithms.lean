import Shared.Cryptography.Definitions.Algorithms
import Shared.Complexity.Definitions.WordMachine

/-!
# Algorithms and their cost

Every theorem holds in two models, with the same model in the hypothesis and in the conclusion. *Cost* is either the
running time of a program for the word RAM with words of logarithmic length, or the size of a Boolean circuit. Both
models come from the shared library. A circuit has fair coins among its inputs, and a program can draw a uniform word in
one step.

A randomized algorithm is described by the distribution of its output on each input, which is a function `X → Law Y`.
-/

noncomputable section
namespace AverageThreeSum
open Complexity Cryptography Filter

/-! ## How inputs and outputs are written -/

/-- The integers of absolute value at most `W`. -/
abbrev Bounded (W : ℕ) : Type := {z : ℤ // |z| ≤ W}

instance {W : ℕ} : Nonempty (Bounded W) := ⟨⟨0, by simp⟩⟩

instance {W : ℕ} : Fintype (Bounded W) := .subtype (Finset.Icc (-W : ℤ) W) fun _ => Finset.mem_Icc.trans abs_le.symm

/-- The elements of a type are written as strings of bits, all of the same length. -/
class Written (X : Type) where
  length : ℕ
  write : X → Vector Bool length

export Written (write)

/-- A number `v ≤ largest` in binary. -/
def binary (largest v : ℕ) : Vector Bool largest.size := .ofFn fun i => v.testBit i

section
variable {X Y : Type} [Written X] [Written Y] {n : ℕ}

instance : Written Bool := ⟨1, fun b => #v[b]⟩
instance : Written (Fin n) := ⟨_, fun i => binary (n - 1) i⟩
instance : Written (ZMod n) := ⟨_, fun z => binary (n - 1) z.val⟩
instance : Written (Bounded n) := ⟨_, fun z => binary (2 * n) (z.val + n).toNat⟩
instance : Written (X × Y) := ⟨_, fun p => write p.1 ++ write p.2⟩
instance : Written (Fin n → X) := ⟨_, fun x => (Vector.ofFn fun i => write (x i)).flatten⟩
instance {p : X → Prop} : Written {x // p x} := ⟨_, fun x => write x.val⟩

/-- An absent value is a string of zeros, and a value that is present follows a one. -/
instance : Written (Option X) := ⟨1 + Written.length X, fun
  | none => .replicate _ false
  | some x => #v[true] ++ write x⟩

/-- The input or output wires of a circuit. -/
def wires (x : X) : Fin (Written.length X) → Bool := fun i => (write x)[i]

/-- The input or output of a program, one bit to a word. Packing the bits would save a logarithmic factor, which is
absorbed by the strict inequalities between exponents in the theorems. -/
def cells (x : X) : List ℕ := (write x).toList.map Bool.toNat

end

/-! ## Cost -/

inductive Cost
  | time
  | size

/-- For all large `n`, the algorithm `A n` has cost at most `n ^ a`.
* Time: one program, given `n` and an input, always halts within `n ^ a` steps, and its output has the law `A n`.
* Size: a circuit does the same with at most `n ^ a` gates of fan-in two, as many coins, and as many inputs and outputs.
-/
def Cost.AtMost {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] (cost : Cost) (A : ∀ n, X n → Law (Y n))
    (a : ℝ) : Prop :=
  match cost with
  | time => ∃ machine : WordRAM.Machine, ∀ᶠ n in atTop, ∀ x,
      machine.OutputsLaw (n :: cells x) ((A n x).map cells) ⌊(n : ℝ) ^ a⌋₊
  | size => ∀ᶠ n in atTop, Written.length (X n) + Written.length (Y n) ≤ ⌊(n : ℝ) ^ a⌋₊ ∧
      ∃ circuit, HasRandomCirc circuit ⌊(n : ℝ) ^ a⌋₊ ∧ ∀ x, circuit (wires x) = (A n x).map wires

/-! ## Solving a problem -/

/-- A computational problem at one length, in the worst case or on random inputs. -/
structure Problem where
  (Input Output : Type)
  [input : Written Input]
  [output : Written Output]
  /-- The probability that an algorithm succeeds. For a distinguisher, this is its advantage. -/
  success : (Input → Law Output) → ℝ

attribute [instance] Problem.input Problem.output

/-- A randomized algorithm with the inputs and outputs of `R`, for each length. -/
abbrev Algorithm (R : ℕ → Problem) : Type := ∀ n, (R n).Input → Law (R n).Output

/-- For all large `n`, an algorithm of cost `n ^ ϑ` has success at least `p n`. -/
def HasSolver (cost : Cost) (R : ℕ → Problem) (ϑ : ℝ) (p : ℕ → ℝ) : Prop :=
  ∃ A : Algorithm R, cost.AtMost A ϑ ∧ ∀ᶠ n in atTop, p n ≤ (R n).success (A n)

/-- For all large `N`, an algorithm of cost `N ^ τ` has success at least 2/3. -/
def Solvable (cost : Cost) (Q : ℕ → Problem) (τ : ℝ) : Prop := HasSolver cost Q τ fun _ => 2 / 3

/-- There is a solver with success `n ^ (-o(1))` and cost `n ^ (ϑ + o(1))`. -/
def HasWeakSolver (cost : Cost) (R : ℕ → Problem) (ϑ : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), HasSolver cost R (ϑ + δ) fun n => (n : ℝ) ^ (-δ)

/-- `Q` reduces to `R`, length by length. Every algorithm of cost `n ^ ϑ` for `R` gives one of cost `N ^ τ` for `Q`.
At a large length `N`, the second has error at most `N ^ (-5)` if the first has success at least `n ^ (-x)` at the
single length `n = ⌊N ^ ι⌋`. For `0 < ι ≤ 1`, every `n` is of this form. -/
def Reduces (cost : Cost) (Q : ℕ → Problem) (τ : ℝ) (R : ℕ → Problem) (ϑ x ι : ℝ) : Prop :=
  ∀ A : Algorithm R, cost.AtMost A ϑ → ∃ B : Algorithm Q, cost.AtMost B τ ∧
    ∀ᶠ N : ℕ in atTop,
      let n := ⌊(N : ℝ) ^ ι⌋₊
      (n : ℝ) ^ (-x) ≤ (R n).success (A n) → 1 - 1 / (N : ℝ) ^ 5 ≤ (Q N).success (B N)

end AverageThreeSum
