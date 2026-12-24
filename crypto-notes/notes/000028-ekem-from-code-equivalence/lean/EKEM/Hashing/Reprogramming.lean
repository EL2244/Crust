import EKEM.Definitions.KEM

/-! # Two changes that the reduction makes to the hash function

It plants its own code in the value of `expand` at one seed, and it makes every tag reveal its message to the holder of
a second random function. Neither change can be noticed. -/

noncomputable section
namespace EKEM
open Finset

/-! ## Planting a code -/

/-- The matrix and the pad of a first code. -/
abbrev FirstCode : Type := Matrix (Fin R) (Fin R) F × (Fin R → F)

/-- The symbols from which `readMatrix` makes `M`. -/
def matrixSymbols (M : FirstCode) : List F :=
  (List.finRange (half + w)).flatMap (fun i => entries (M.1 (i.castAdd w)) {j | i.castAdd w < j}) ++ .ofFn M.2

/-- Two-byte integer number `i` of a string. -/
def sample (s : ℕ → Bool) (i : ℕ) : ℕ := number (first 16 fun b => s (16 * i + b))

/-- How many of the first `i` samples are accepted. -/
def accepted (s : ℕ → Bool) (i : ℕ) : ℕ := (List.range i).countP fun j => sample s j < 37 ^ 3

/-- Sample number `i`, after `y` has been added to the list of symbols. -/
def shiftedSample (y : List F) (s : ℕ → Bool) (i : ℕ) : ℕ :=
  if i < samples ∧ sample s i < 37 ^ 3 then
    ∑ d ∈ range 3, 37 ^ d * (((sample s i / 37 ^ d : ℕ) : F) + y.getD (3 * accepted s i + d) 0).val
  else sample s i

/-- Adds `y` to the symbols that rejection sampling takes from `s`. The same samples are accepted as before. -/
def addSymbols (y : List F) (s : ℕ → Bool) (k : ℕ) : Bool := (shiftedSample y s (k / 16)).testBit (k % 16)

/-- The hash value `s`, overwritten so that it gives the code `M`. -/
def plant (M : FirstCode) (s : ℕ → Bool) : ℕ → Bool := addSymbols (matrixSymbols (M - (readMatrix s).getD 0)) s

/-! ## Tags that reveal their message (Step 2) -/

/-- The `length` bits of `x` from `start` on. -/
def slice (start length : ℕ) (x : List Bool) : List Bool := first length fun k => padded x (start + k)

/-- The pair `(id, K)` of an input for the coins, the tag or the shared key. It has 32 and 66 bytes, and follows the
first 17 bytes of the header. -/
def pairIn (x : List Bool) : List Bool := slice 136 784 x

/-- The hash function `H`, except that the last 66 bytes of the tag of `(id, K)` are `K ⊕ f (id, χ)`, where `χ` is the
first 206 bytes. -/
def revealingTags (f H : Hash) : Hash := fun x k =>
  if x = header 12 (pairIn x) ∧ 1648 ≤ k ∧ k < 2176 then
    padded x (392 + (k - 1648)) ^^ f (slice 136 256 x ++ first 1648 (H x)) (k - 1648)
  else H x k

/-- The number of bits in a ciphertext before its tag. -/
irreducible_def bodyLength : ℕ := 8 * (10248940 - 272)

/-- The encoded message that the tag of `ct` reveals. -/
def extract (f : Hash) (id ct : List Bool) : List Bool :=
  first 528 fun k => padded ct (bodyLength + (1648 + k)) ^^ f (id ++ slice bodyLength 1648 ct) k

end EKEM
