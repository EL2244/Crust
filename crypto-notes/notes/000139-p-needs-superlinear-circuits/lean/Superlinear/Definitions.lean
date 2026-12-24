import Shared.Complexity.Definitions.Bits
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Probability.Fourier.Definitions
import Shared.Quantum.Definitions.Circuits

/-! # Definitions

The class `P`, Boolean circuits (`HasCirc f s`: at most `s` gates, each any function of two bits, compute `f`), quantum
gates and probability distributions (`Law`) come from the shared library. `bitSign b` is (-1)ᵇ. -/

noncomputable section
namespace Superlinear
open Complexity Shared.Quantum Matrix Finset

/-- Strings of `w` bits. They serve as words and as addresses. -/
abbrev Word (w : ℕ) : Type := Fin w → F2

variable {α β : Type} [Bits α] [Bits β]

/-! ## Quantum circuits, and the number of gates that a task needs -/

/-- The bits of `x`, as a basis state. -/
def bitsOf (x : α) : Idx α → Bool := fun i => bit i x = 1

open Classical in
/-- On every input `x`, one quantum circuit of at most `s` gates has the output distribution `f x`. A gate is any
unitary on at most `k` qubits. Beside the input there are any number of qubits in any state, the advice, and they are
not counted. At the end the output qubits are measured.

The paper allows channels as gates, and mixed advice. `Definitions/Channels.lean` has that model, and the statement
`ChannelsAddNothing` reduces it to this one. -/
def HasQuantumCirc (k : ℕ) (f : α → Law β) (s : ℕ) : Prop :=
  letI := Fintype.ofFinite (Idx α)
  ∃ (a : ℕ) (advice : Ket (Fin a → Bool)) (C : QCircuit (gatesOn k) (Idx α ⊕ Fin a)) (output : Idx β → Idx α ⊕ Fin a),
    IsState advice ∧ C.length ≤ s ∧ ∀ (x : α) (E : (Idx β → Bool) → Prop),
      (f x).pr (fun y => E (bitsOf y)) = outcomeProb (C.op *ᵥ inputState (bitsOf x) advice) fun z => E (z ∘ output)

/-- Every Boolean circuit for the task has more than `bound` gates, and so has every bounded-error quantum circuit with
gates on `k` qubits. `task x y` says that `y` is a right answer on the input `x`. -/
structure NeedsMoreThan (k : ℕ) (task : α → β → Prop) (bound : ℝ) : Prop where
  boolean : ∀ (f : α → β) (s : ℕ), HasCirc f s → (∀ x, task x (f x)) → bound < s
  quantum : ∀ (f : α → Law β) (s : ℕ), HasQuantumCirc k f s → (∀ x, 2 / 3 ≤ (f x).pr (task x)) → bound < s

/-! ## The three hard problems -/

/-- The number that is written on `length` bits of `x` from the place `start` on, lowest bit first. -/
def numberAt (x : List Bool) (start length : ℕ) : ℕ := ∑ i ∈ range length, (x.getD (start + i) false).toNat * 2 ^ i

/-- The hard language. The first `p` bits of the input give a word length `w`. Then come three arrays `a`, `Y` and `Z`,
each of `t` lists of `2 ^ w` words, where `t` is the largest power of two that fits. The answer is the parity of all the
inner products ⟨Y(ι, a(ι, j)), Z(ι, j)⟩. -/
def lookupParity : Lang := {x |
  let p := Nat.log 2 x.length / 2
  let w := numberAt x 0 p
  let t := 2 ^ Nat.log 2 ((x.length - p) / (3 * w * 2 ^ w))
  let place (array ι j : ℕ) := p + ((array * t + ι) * 2 ^ w + j) * w
  let a (ι j : ℕ) := numberAt x (place 0 ι j) w
  let Y (ι j b : ℕ) := numberAt x (place 1 ι j + b) 1
  let Z (ι j b : ℕ) := numberAt x (place 2 ι j + b) 1
  w.isPowerOfTwo ∧ w ≤ p ∧ p + 3 * w * 2 ^ w ≤ x.length ∧
    Odd (∑ ι ∈ range t, ∑ j ∈ range (2 ^ w), ∑ b ∈ range w, Y ι (a ι j) b * Z ι j b)}

/-- Sorting `2 ^ w` words by distinct keys of `w` bits. Every key then occurs once, so the word with the key `j` belongs
at the place `j`. -/
def Sorts (w : ℕ) : (Word w → Word w) × (Word w → Word w) → (Word w → Word w) → Prop
  | (key, word), sorted => Function.Injective key → ∀ i, sorted (key i) = word i

/-- There are at most three ones in each row and in each column. -/
def Sparse {n : ℕ} (A : Matrix (Fin n) (Fin n) F2) : Prop :=
  ∀ i, hammingNorm (A.row i) ≤ 3 ∧ hammingNorm (A.col i) ≤ 3

/-- Given `u` and `v` such that `A + diag u` is invertible, find the first coordinate of the solution of
`(A + diag u) x = v`. -/
def FirstCoordinate {n : ℕ} (A : Matrix (Fin n) (Fin n) F2) : Word n × Word n → F2 → Prop
  | (u, v), answer => IsUnit (A + diagonal u) → ∀ x, (A + diagonal u) *ᵥ x = v → ∀ h : 0 < n, answer = x ⟨0, h⟩

/-! ## Guessing a parity of permuted words -/

/-- `t` lists, each with a word of `b` bits at every address of `w` bits. -/
abbrev Lists (t w b : ℕ) : Type := Fin t → Word w → Word b

/-- In list number `ι`, the word at the address `j` moves to the address `π ι j`. -/
def permute {t w b : ℕ} (π : Fin t → Equiv.Perm (Word w)) (Y : Lists t w b) : Lists t w b :=
  fun ι j => Y ι ((π ι).symm j)

/-- A predictor sees the permuted labels, which describe `π`, and the arrays `Y` and `Z`, and guesses the inner product
of `πY` and `Z`. Here `e` is the expected sign of its guess. For each `π` it is credited with the absolute value of its
correlation. -/
def meanCorrelation {t w : ℕ} (labels : Lists t w (2 * w))
    (e : Lists t w (2 * w) × Lists t w w × Lists t w w → ℝ) : ℝ :=
  (unif (Fin t → Equiv.Perm (Word w))).ex fun π =>
    |(unif (Lists t w w × Lists t w w)).ex fun (Y, Z) =>
      e (permute π labels, Y, Z) * bitSign (∑ ι, ∑ j, permute π Y ι j ⬝ᵥ Z ι j)|

/-! ## Signed sums, and two ways of moving data -/

/-- Two bits stand for a value 0, 1 or -1. -/
def signedValue (b : F2 × F2) : ℝ := if b.1 = 0 then 0 else bitSign b.2

/-- `F` is a signed sum of size `s`: up to a power of two, it adds up the values 0, 1 or -1 of a circuit of `s` gates,
over all settings of at most `s` further input bits. -/
def IsSignedSum (F : α → ℝ) (s : ℕ) : Prop :=
  ∃ (z e : ℕ) (σ : α × Word z → F2 × F2), e ≤ z ∧ z ≤ s ∧ HasCirc σ s ∧ ∀ x, F x = (∑ y, signedValue (σ (x, y))) / 2 ^ e

/-- Signed sums compute `F` with `κ` gates for each of `data` bits, with an error that is exponentially small in `data`.
With `θ` times as many gates, the error is raised to the power `θ`. -/
def HasOverhead (F : α → ℝ) (data κ : ℕ) : Prop :=
  ∀ θ ≥ 1, ∃ F', IsSignedSum F' (θ * κ * data) ∧ ∀ x, |F' x - F x| ≤ 1 / 2 ^ (θ * data)

/-- The product of `2 ^ m` entries of a table whose addresses have `p` bits. -/
def lookups (p m : ℕ) : (Word p → F2 × F2) × (Word m → Word p) → ℝ
  | (table, address) => ∏ i, signedValue (table (address i))

open Classical in
/-- The test that `y` results from translating each of the `S` arrays of `x` by `g`. -/
def translations (p S : ℕ) : Word p × (Fin S → Word p → F2) × (Fin S → Word p → F2) → ℝ
  | (g, x, y) => if ∀ ι f, y ι (f + g) = x ι f then 1 else 0

/-- Look-ups of address length `p` have overhead `κ`, if enough of them are done together. -/
def LookupsHaveOverhead (p κ : ℕ) : Prop := ∃ m ≥ p, HasOverhead (lookups p m) (p * 2 ^ m) κ

/-- Translations of address length `p` have overhead `κ`, if enough of them are done together. -/
def TranslationsHaveOverhead (p κ : ℕ) : Prop := ∃ S ≥ 1, HasOverhead (translations p S) (S * 2 ^ p) κ

end Superlinear
