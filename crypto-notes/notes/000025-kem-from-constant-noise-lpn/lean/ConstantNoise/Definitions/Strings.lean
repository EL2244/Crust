import Shared.Cryptography.Definitions.Attackers
import Shared.Complexity.Bits.Binary

/-!
# Strings, and how values are written as strings

`Str l` is a vector of `l` bits. Integers are little-endian: `bin l i` is the lowest `l` bits of `i`, and `num x` is the
integer with the bits `x`.
-/

noncomputable section
namespace ConstantNoise
export Complexity (F2 bin num)
export Cryptography (Str)

/-- An infinite sequence of bits. -/
abbrev Tape : Type := ℕ → F2

def Tape.take (s : Tape) (l : ℕ) : Str l := fun i => s i

def Tape.drop (s : Tape) (l : ℕ) : Tape := fun i => s (l + i)

/-- Values of `α` are written as strings of one length. `ofBits` reads a value from the beginning of a tape. -/
class Format (α : Type) where
  bitLength : ℕ
  toBits : α → List F2
  ofBits : Tape → α

export Format (bitLength toBits ofBits)
variable {α β : Type} [Format α] [Format β]

instance : Format F2 := ⟨1, fun b => [b], fun s => s 0⟩

/-- A tuple is the concatenation of its parts. -/
instance : Format (α × β) :=
  ⟨bitLength α + bitLength β, fun p => toBits p.1 ++ toBits p.2, fun s => (ofBits s, ofBits (s.drop (bitLength α)))⟩

/-- An array is the concatenation of its entries. So a matrix is written row by row. -/
instance {l : ℕ} : Format (Fin l → α) :=
  ⟨l * bitLength α, fun x => (List.ofFn fun i => toBits (x i)).flatten, fun s i => ofBits (s.drop (i * bitLength α))⟩

/-- The bits of a value, followed by zeros. -/
def tape (a : α) : Tape := fun i => (toBits a).getD i 0

/-- The same bits, read as a value of another type. This splits, joins, shortens, or pads with zeros. -/
def reread (a : α) : β := ofBits (tape a)

/-- The string [i] of eight bytes. -/
def word (i : ℕ) : Str 64 := bin 64 i

/-- A uniform set of `w` of the `n` rows of a matrix, for `w ≤ n`. -/
def uniformSet (n w : ℕ) : Law (Finset (Fin n)) := (unif (Finset (Fin n))).cond (·.card = w)

/-- The syndrome x A: the sum of the rows of `A` that are in the set `x`. -/
def syndrome {n k : ℕ} (x : Finset (Fin n)) (A : Fin n → Str k) : Str k := ∑ i ∈ x, A i

end ConstantNoise
