import UnconditionalEncryption.Statements
import UnconditionalEncryption.Parameters
import Shared.Complexity.Definitions.WordRAM

/-!
# A computer breaks the scheme in linear time

The computer is the word RAM of the shared library. Its input and its output are lists of numbers, so we first say how data are
written down: tuples from left to right, and tables entry by entry, with one word for each bit or number.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Matrix
set_option synthInstance.maxSize 2048

/-! The entries of a table are listed in the natural order: strings as binary numbers, lowest bit first, and pairs lexicographically.
These instances take the place of Mathlib's, so that the number of an entry is given by a formula. -/

scoped instance {n} : FinEnum (Fin n) := ⟨n, .refl _⟩
scoped instance : FinEnum F2 := ⟨2, .refl _⟩
scoped instance {v} : FinEnum (Str v) := ⟨2 ^ v, finFunctionFinEquiv (m := 2)⟩
scoped instance {ι κ : Type} [i : FinEnum ι] [k : FinEnum κ] : FinEnum (ι × κ) :=
  ⟨i.card * k.card, (i.equiv.prodCongr k.equiv).trans finProdFinEquiv⟩

/-- Data as a list of words. -/
class Words (α : Type) where
  words : α → List ℕ

export Words (words)

instance : Words ℕ := ⟨fun n => [n]⟩
instance {n} : Words (Fin n) := ⟨fun i => [i.val]⟩
instance : Words F2 := ⟨fun b => [b.val]⟩
instance {α β} [Words α] [Words β] : Words (α × β) := ⟨fun x => words x.1 ++ words x.2⟩
instance {ι : Type} {α : ι → Type} [FinEnum ι] [∀ i, Words (α i)] : Words (∀ i, α i) :=
  ⟨fun table => (FinEnum.toList ι).flatMap fun i => words (table i)⟩

instance {k} : Words (Layout k) := ⟨fun Λ => [Λ.w, Λ.v, 2 ^ Λ.v, Λ.perCell, Λ.groups, Λ.groupSize]⟩
instance {H L} : Words (PuzzleSystem H L) := ⟨fun S => words (2 ^ S.m, S.blocks, S.pos, S.vec)⟩

/-- A wire of a circuit is an input, a constant or a gate. -/
instance {k s} : Words (Fin k ⊕ F2 ⊕ Fin s) :=
  ⟨fun | .inl i => [0, i.val] | .inr (.inl b) => [1, b.val] | .inr (.inr g) => [2, g.val]⟩
instance {k ℓ} : Words (Netlist (Fin k) (Fin ℓ)) := ⟨fun C => words (gates C, C.2.op, C.2.left, C.2.right, C.2.out)⟩

/-- Eve's computer is given the dimensions of the scheme, the two puzzle systems and a circuit for the pad, and then a public key
and a ciphertext. -/
def Design.input {ℓ : ℕ} (D : Design ℓ) (pad : Netlist (Fin D.k) (Fin ℓ)) (pk : D.PublicKey) (c : D.Ciphertext) : List ℕ :=
  words (ℓ, D.k, D.lengths, D.protocol.H, D.protocol.L, D.layout, D.protocol.outer, D.protocol.inner, pad, pk, c)

/-- **Proposition 15.1, for random-access machines.** One program decrypts Construction 14.3 with words of `O(log n)` bits. Its time is
linear in the length of the public key, which is at most `n`. -/
def BrokenByRAM : Prop :=
  ∃ program : WordRAM.Program, ∀ c₀, ∃ C, ForLargeRatios fun n ℓ =>
    ∀ D : Design ℓ, D.IsStandard c₀ n (maxWordLength n ℓ) → len D.PublicKey ≤ n ∧
    ∀ pad : Netlist (Fin D.k) (Fin ℓ), gates pad ≤ c₀ * ℓ → (∀ κ, pad.run κ = D.G *ᵥ κ) →
    ∀ x m γ, program.Outputs (C * Nat.log 2 n) (D.input pad (D.publicKey x) (D.encrypt (D.publicKey x) m γ)) []
      (words m) (C * len D.PublicKey)

end UnconditionalEncryption
