import UnconditionalEncryption.Puzzles
import Shared.Complexity.Bits.Basic

/-!
# The scheme (Section 14.1)

The scheme runs the puzzle protocol on many small tables, and compresses the key bits into a one-time pad. The public key
does not list the tables. It holds databases and, for each cell, a list of look-ups, and the cell is the sum of their
answers. A circuit of linear size can make a few of these look-ups, but not many.

This file defines the scheme for arbitrary parameters, as three functions. `Parameters` has the paper's choice.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Matrix
set_option synthInstance.maxSize 2048

/-! ## The tables (Definition 14.2) -/

/-- The look-ups of one word length. Words have `w` bits and addresses have `v` bits. The `k` executions are divided into
groups of consecutive ones, and each group has its own database. -/
structure Layout (k : ℕ) : Type where
  (w v perCell groups groupSize : ℕ)
  split : groups * groupSize = k

namespace Layout
variable {k : ℕ} (Λ : Layout k) (Cell : Type)

/-- Execution `i` is in the group `i / groupSize`. -/
def group (i : Fin k) : Fin Λ.groups := (i.cast Λ.split.symm).divNat

abbrev Database : Type := Str Λ.v → Str Λ.w

/-- A look-up is an address and a word. Its answer is the inner product of this word with the word at the address. -/
abbrev Lookup : Type := Str Λ.v × Str Λ.w

/-- A database for each group, and a list of look-ups for each cell of each table. -/
abbrev Data : Type := (Fin Λ.groups → Λ.Database) × ((Fin k × Cell) × Fin Λ.perCell → Λ.Lookup)

variable {Cell}

/-- The answer to look-up number `q`. -/
def answer (x : Λ.Data Cell) (q : (Fin k × Cell) × Fin Λ.perCell) : F2 := x.1 (Λ.group q.1.1) (x.2 q).1 ⬝ᵥ (x.2 q).2

/-- The sum of the answers to the look-ups of a cell. -/
def cell (x : Λ.Data Cell) (c : Fin k × Cell) : F2 := ∑ j, Λ.answer x (c, j)

end Layout

/-- The public choices that determine the scheme: the two puzzle systems, the number `k` of executions, the linear map `G`
that turns their key bits into a pad, and a layout for each of several word lengths. -/
structure Design (ℓ : ℕ) : Type where
  protocol : Protocol
  k : ℕ
  G : Matrix (Fin ℓ) (Fin k) F2
  lengths : ℕ
  layout : Fin lengths → Layout k

namespace Design
variable {ℓ : ℕ} (D : Design ℓ)

/-- The cells of all the tables. -/
abbrev Cells : Type := Fin D.k × D.protocol.Cell

/-- The paper's `x`: the databases and look-ups of all word lengths. -/
abbrev Description : Type := ∀ j, (D.layout j).Data D.protocol.Cell

/-- The paper's `F(x)`: in each cell, the sum of the answers to its look-ups of all word lengths. -/
def F (x : D.Description) : D.Cells → F2 := fun c => ∑ j, (D.layout j).cell (x j) c

/-- Table number `i` of `o + F(x)`. The uniform offsets `o` make the tables uniform and independent of `x`. -/
def table (x : D.Description) (o : D.Cells → F2) (i : Fin D.k) : D.protocol.Table := fun c => o (i, c) + D.F x (i, c)

/-! ## The three algorithms (Construction 14.3) -/

abbrev GenCoins : Type := D.Description × (D.Cells → F2) × (Fin D.k → D.protocol.AliceCoins)
abbrev EncCoins : Type := Fin D.k → D.protocol.BobCoins
abbrev PublicKey : Type := D.Description × (D.Cells → F2) × (Fin D.k → D.protocol.AliceMessage)
abbrev SecretKey : Type := Fin D.k → D.protocol.AliceSecret
abbrev Ciphertext : Type := (Fin D.k → D.protocol.BobMessage) × Str ℓ

/-- The public key describes the tables, and holds Alice's message for each. -/
def publicKey : D.GenCoins → D.PublicKey
  | (x, o, α) => (x, o, fun i => D.protocol.aliceMessage (D.table x o i) (α i))

/-- The secret key is her hidden bits and her flags. -/
def secretKey : D.GenCoins → D.SecretKey
  | (x, o, α) => fun i => D.protocol.aliceSecret (D.table x o i) (α i)

/-- Bob sends his message for each table, and adds the compressed key bits to the plaintext. -/
def encrypt : D.PublicKey → Str ℓ → D.EncCoins → D.Ciphertext
  | (x, o, y), m, γ =>
    (fun i => D.protocol.bobMessage (D.table x o i) (y i) (γ i),
      D.G *ᵥ (fun i => D.protocol.bobKey (D.table x o i) (y i) (γ i)) + m)

/-- Alice finds the key bits and removes the pad. -/
def decrypt (η : D.SecretKey) (c : D.Ciphertext) : Str ℓ := D.G *ᵥ (fun i => D.protocol.aliceKey (η i) (c.1 i)) + c.2

theorem decrypt_encrypt (x : D.GenCoins) (m : Str ℓ) (γ : D.EncCoins) :
    D.decrypt (D.secretKey x) (D.encrypt (D.publicKey x) m γ) = m := by
  simp only [decrypt, secretKey, encrypt, publicKey, Protocol.keys_agree]
  exact LinearBits.add_add_cancel_left _ _

end Design

/-! ## Circuits that compute the three algorithms -/

/-- The bits of `x`, listed in the order `σ`. -/
def listBits {X : Type} [Bits X] {n : ℕ} (σ : Fin n ≃ Idx X) (x : X) : Str n := fun i => bit (σ i) x

/-- Listing the bits is a bijection. -/
def listBitsEquiv {X : Type} [AddCommGroup X] [Bits X] [LinearBits X] {n : ℕ} (σ : Fin n ≃ Idx X) : X ≃ Str n :=
  (bitsEquiv X).toEquiv.trans (σ.symm.arrowCongr (.refl F2))

/-- The circuits of `S` compute the algorithms of `D`, when the bits of the coins, the keys and the ciphertext are listed in
some fixed order. -/
structure Implementation {ℓ : ℕ} (D : Design ℓ) (S : Scheme ℓ) : Type where
  genCoins : Fin S.genCoins ≃ Idx D.GenCoins
  encCoins : Fin S.encCoins ≃ Idx D.EncCoins
  pk : Fin S.pkLength ≃ Idx D.PublicKey
  sk : Fin S.skLength ≃ Idx D.SecretKey
  ct : Fin S.ctLength ≃ Idx D.Ciphertext
  publicKey_eq : ∀ x, S.publicKey (listBits genCoins x) = listBits pk (D.publicKey x)
  secretKey_eq : ∀ x, S.secretKey (listBits genCoins x) = listBits sk (D.secretKey x)
  encrypt_eq : ∀ key m γ, S.encrypt (listBits pk key) m (listBits encCoins γ) = listBits ct (D.encrypt key m γ)
  decrypt_eq : ∀ η c, S.decrypt (listBits sk η) (listBits ct c) = D.decrypt η c

/-- The scheme is perfectly correct, because the keys of the protocol always agree. -/
theorem Implementation.perfectlyCorrect {ℓ : ℕ} {D : Design ℓ} {S : Scheme ℓ} (I : Implementation D S) :
    S.PerfectlyCorrect := by
  intro x m y
  obtain ⟨x, rfl⟩ : ∃ x', listBits I.genCoins x' = x := (listBitsEquiv I.genCoins).surjective x
  obtain ⟨γ, rfl⟩ : ∃ γ, listBits I.encCoins γ = y := (listBitsEquiv I.encCoins).surjective y
  rw [I.publicKey_eq, I.secretKey_eq, I.encrypt_eq, I.decrypt_eq, D.decrypt_encrypt]

end UnconditionalEncryption
