import Mathlib

/-! # The cipher -/

noncomputable section
namespace ManyRounds
open Function

/-- A field with 2^u elements, written as strings of u bits so that addition is XOR. -/
structure BinaryField (u : ℕ) where
  carrier : Type
  [field : Field carrier]
  write : carrier ≃+ (Fin u → ZMod 2)

variable {D u : ℕ} {K : Type} [Field K]

attribute [instance] BinaryField.field

instance : CoeSort (BinaryField u) Type := ⟨BinaryField.carrier⟩

instance (K : BinaryField u) : Finite K := .of_injective K.write K.write.injective

/-! ## The cipher of the introduction -/

/-- A word has a left half, numbered 0, and a right half, numbered 1. If a half has u bits, there are N = 4^u words. -/
abbrev Word (K : Type) : Type := Fin 2 → K

/-- A network of r rounds. The key has its own S-box for every round and every place in the block. Round j applies the
S-boxes and then the public map `linear j`, except that the last round ends after the S-boxes. -/
def network {Place : Type} (r : ℕ) (linear : ℕ → (Place → Word K) → Place → Word K)
    (key : Fin r → Place → Equiv.Perm (Word K)) (plaintext : Place → Word K) : Place → Word K :=
  Fin.foldl r (init := plaintext) fun x j =>
    let y := fun p => key j p (x p)
    if j.val + 1 < r then linear j y else y

/-- A block is a square array of words, indexed by row and column. -/
abbrev Block (D : ℕ) (K : Type) : Type := Fin D × Fin D → Word K

/-- The halves s of the words in column c are multiplied by the matrix `M c s`. -/
def mixColumns (M : Fin D → Fin 2 → Matrix (Fin D) (Fin D) K) (y : Block D K) : Block D K :=
  fun (i, c) s => ∑ k, M c s i k * y (k, c) s

/-- In row i, left halves move i places to the left and right halves move i places to the right, modulo D. -/
def shiftRows (y : Block D K) : Block D K :=
  fun (i, c) s => y (i, if s = 0 then c + i else c - i) s

/-- **The cipher of the introduction,** with r rounds and the matrices `M j` in round j. -/
def cipher (r : ℕ) (M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K) :
    (Fin r → Fin D × Fin D → Equiv.Perm (Word K)) → Block D K → Block D K :=
  network r fun j y => shiftRows (mixColumns (M j) y)

/-- The two properties that the matrices must have. -/
structure IsSuitable (M : Matrix (Fin D) (Fin D) K) : Prop where
  /-- (MDS) All square submatrices are invertible. -/
  mds : ∀ n (rows columns : Fin n → Fin D), Injective rows → Injective columns → IsUnit (M.submatrix rows columns)
  /-- (Cross-ratio) No cross ratio lies in a proper subfield. -/
  crossRatio : ∀ i i' k k', i ≠ i' → k ≠ k' → ∀ F : Subfield K, M i k * M i' k' / (M i k' * M i' k) ∈ F → F = ⊤

/-! ## The cipher with any Latin squares (Section 8)

The shifts only determine which columns feed which S-boxes. So we name a cell by the two columns that feed it, and let
any Latin square say in which column it lies. -/

/-- The half s of the word in the cell β comes from the column `β s` of the previous round. -/
abbrev Cell (D : ℕ) : Type := Fin 2 → Fin D

abbrev State (D : ℕ) (K : Type) : Type := Cell D → Word K

/-- The public part of a cipher of width D whose half-words have u bits. -/
structure Design (D u : ℕ) where
  K : BinaryField u
  /-- The column in which a cell lies in round j. -/
  column : ℕ → Cell D → Fin D
  /-- Each column has exactly one cell whose half s comes from a given column. -/
  latin : ∀ j s, Bijective fun β : Cell D => (β s, column j β)
  /-- The matrix for round j, column c and half s. -/
  matrix : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K
  suitable : ∀ j c s, IsSuitable (matrix j c s)

/-- The linear layer. The half s of the cell β is a combination of the halves s in the column `β s`. The other column
that feeds β selects the row of the matrix, and the cells γ of one column are numbered by `γ 0`. -/
def Design.mix (C : Design D u) (j : ℕ) (y : State D C.K) : State D C.K :=
  fun β s => ∑ γ with C.column j γ = β s, C.matrix j (β s) s (β (s + 1)) (γ 0) * y γ s

def Design.cipher (C : Design D u) (r : ℕ) : (Fin r → Cell D → Equiv.Perm (Word C.K)) → State D C.K → State D C.K :=
  network r C.mix

end ManyRounds
