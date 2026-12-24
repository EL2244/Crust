import Shared.Complexity.Bits.Binary
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.DecisionTree
import Shared.Probability.Fourier.Definitions
import Shared.ProofSystems.CNF

/-! # The models and the functions

Circuits, decision trees and CNFs come from the shared library, and so does the following notation. A type with `Bits`
is built from bits by pairs and arrays; `Idx α` are the positions of its bits and `len α` is their number.
`HasCirc f s` says that an ordinary circuit, with at most `s` gates that read two bits each, computes `f`. `num x` is
the number with the binary digits `x`, lowest first. `unif α` is the uniform distribution, and `bitSign b` is (-1)ᵇ.

`Sanity.lean` tests these definitions. -/

noncomputable section
namespace ArbitraryGates
open Complexity ProofSystems

/-! ## Three models -/

section
variable {α β : Type} [Bits α] [Bits β]

/-- The bits of `x`, as truth values. -/
def truthValues (x : α) : Idx α → Bool := fun i => bit i x = 1

/-- A circuit with arbitrary gates and at most `s` wires computes `f`. A gate may read any number of bits, at one wire
each, and return any function of them. Neither the depth nor the number of gates is limited. -/
def HasWires (f : α → β) (s : ℕ) : Prop :=
  ∃ C : Circuit (Idx α) (Idx β), C.wires ≤ s ∧ ∀ x, C.eval (truthValues x) = truthValues (f x)

/-- Valiant's model. With the help of `r` common bits, which are any function of the input and are free to read, each
bit of `f` is found with at most `d` probes into the input. The probes may be adaptive and may depend on the common
bits, so the model is more generous than the classical one. -/
def HasProbes (f : α → β) (r d : ℕ) : Prop :=
  ∃ (common : α → Fin r → Bool) (tree : (Fin r → Bool) → Idx β → DecisionTree (Idx α) Bool),
    (∀ y i, (tree y i).depth ≤ d) ∧ ∀ x i, (tree (common x) i).eval (truthValues x) = truthValues (f x) i

/-- `f` is a disjunction of at most `m` CNFs, each with any number of clauses of at most `k` literals. -/
def IsOrOfCNFs (f : α → F2) (k m : ℕ) : Prop :=
  ∃ r ≤ m, ∃ ψ : Fin r → CNF (Idx α), (∀ i, (ψ i).WidthAtMost k) ∧ ∀ x, f x = 1 ↔ ∃ i, (ψ i).Holds (truthValues x)

open Classical in
/-- `f` is a threshold function of such CNFs, with integer weights of total absolute value at most `m`. -/
def IsThresholdOfCNFs (f : α → F2) (k m : ℕ) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → CNF (Idx α)) (weight : Fin r → ℤ) (θ : ℤ), (∀ i, (ψ i).WidthAtMost k) ∧ ∑ i, |weight i| ≤ m ∧
    ∀ x, f x = 1 ↔ θ ≤ ∑ i, if (ψ i).Holds (truthValues x) then weight i else 0

/-- The correlation of two Boolean functions, on a uniform input. -/
def correlation {α : Type} [Finite α] [Nonempty α] (f g : α → F2) : ℝ := |(unif α).ex fun x => bitSign (f x + g x)|

end

/-! ## Sorting blocks of words (Definition 6.1) -/

/-- The words of a block in the order of their keys. Mathlib's `Tuple.sort` is stable, so words with equal keys keep
their order. -/
def sortBlock {W k : ℕ} {ω : Type} (key : Fin W → Fin k → F2) (word : Fin W → ω) (p : Fin W) : ω :=
  word (Tuple.sort (num ∘ key) p)

/-- Sorting `W` numbers of `k` bits. -/
def sortNumbers (W k : ℕ) (x : Fin W → Fin k → F2) : Fin W → Fin k → F2 := sortBlock x x

/-- The paper's bⱼ. From one level `j` to the next, addresses, keys and words become `L` times as long. -/
def addressLength (L j : ℕ) : ℕ := L ^ (15 + j)

/-- The number of words in a block. -/
def blockLength (L j : ℕ) : ℕ := 2 * 2 ^ addressLength L j

/-- The number of bits in a key, about three times the logarithm of the block length. -/
def keyLength (L j : ℕ) : ℕ := 3 * addressLength L j

/-- The number of bits in a word, the paper's wⱼ. Words are longer than keys by a large constant factor. -/
def wordLength (L j : ℕ) : ℕ := 128 * L * addressLength L j

/-- `T` blocks, each of `W` strings of `k` bits. -/
abbrev Blocks (T W k : ℕ) : Type := Fin T → Fin W → Fin k → F2

/-- The keys of `T` blocks of the level `j`. -/
abbrev Keys (L j T : ℕ) : Type := Blocks T (blockLength L j) (keyLength L j)

/-- The words of `T` blocks of the level `j`. -/
abbrev Words (L j T : ℕ) : Type := Blocks T (blockLength L j) (wordLength L j)

/-- The paper's πₛX: the words of each of `T` blocks of the level `j`, in the order of their keys. -/
def sortBlocks (L j T : ℕ) : Keys L j T × Words L j T → Words L j T
  | (s, X) => fun block => sortBlock (s block) (X block)

/-- The inner product of the sorted words with a further string. -/
def sortingForm (L j T : ℕ) : Keys L j T × Words L j T × Words L j T → F2
  | (s, X, Z) => ∑ block, ∑ i, ∑ digit, sortBlocks L j T (s, X) block i digit * Z block i digit

/-! ## The explicit functions, which read the level from their input (Definition 6.2) -/

section
variable {n T W k : ℕ}

/-- Bit `p` of the input, and 0 beyond its end. -/
def bitAt (x : Fin n → F2) (p : ℕ) : F2 := if h : p < n then x ⟨p, h⟩ else 0

/-- Blocks are written one after another, and so are the strings of a block. This is the position of a digit of the
string `i` of a block. -/
def position (block : Fin T) (i : Fin W) (digit : Fin k) : ℕ := (block * W + i) * k + digit

/-- The blocks that are written in the input from the position `start` on. -/
def readBlocks (x : Fin n → F2) (start : ℕ) : Blocks T W k :=
  fun block i digit => bitAt x (start + position block i digit)

/-- Bit `p` of the string on which the blocks `Y` are written. -/
def writeBlocks (Y : Blocks T W k) (p : ℕ) : F2 :=
  ∑ block, ∑ i, ∑ digit, if position block i digit = p then Y block i digit else 0

end

/-- The paper's ν. For n ≥ 3 it is the largest power of two with 3ν ≤ n. The input consists of a control string, the
words X and a string Z, each of this length. -/
def partLength (n : ℕ) : ℕ := 2 ^ Nat.log 2 (n / 3)

/-- **The map Φₙ.** The control string holds log L and the level, on m = log ν bits each, and then the keys. The output
is the sorted words. It is zero if L = 1, if j = 0 or if the blocks would be too long. As in the paper, even the
shortest blocks are too long for n < 3 · 2^262144. -/
def sortingMap (n : ℕ) (x : Fin n → F2) (p : Fin (partLength n)) : F2 :=
  let m := Nat.log 2 (n / 3)
  let L := 2 ^ num fun i : Fin m => bitAt x i
  let j := num fun i : Fin m => bitAt x (m + i)
  let T := partLength n / (blockLength L j * wordLength L j)
  if 2 ≤ L ∧ 1 ≤ j ∧ 4 * addressLength L j ≤ m then
    writeBlocks (sortBlocks L j T (readBlocks x (2 * m), readBlocks x (partLength n))) p
  else 0

/-- **The function fₙ**, the inner product of the sorted words with Z. -/
def sortingParity (n : ℕ) (x : Fin n → F2) : F2 := ∑ p, sortingMap n x p * bitAt x (2 * partLength n + p)

end ArbitraryGates
