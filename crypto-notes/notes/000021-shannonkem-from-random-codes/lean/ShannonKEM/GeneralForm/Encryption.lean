import ShannonKEM.GeneralForm.Channel
import ShannonKEM.GeneralForm.Transform
/-!
# The encryption scheme

The public key consists of the syndromes `u + A v` of the recipient's secret vectors. The sender uses
the syndromes of its own vectors as one-time pads for the slot strings that the message selects. The
recipient applies `strip`, which leaves the codewords of these slots and the noise bits.

The matrix `A` of this file is the transpose of the paper's.
-/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Transform
variable {J : ℕ}

/-- The dimensions of the scheme. -/
structure Parameters where
  /-- The number of columns of the matrix: the paper's k. -/
  k1 : ℕ
  /-- The number of its rows, which is also k in every parameter set. -/
  k2 : ℕ
  /-- The weight of the recipient's vectors. -/
  ta : ℕ
  /-- The weight of the sender's vectors. -/
  tb : ℕ
  /-- The number ℓ_A of the recipient's vectors. -/
  la : ℕ
  /-- The number ℓ_B of the sender's vectors. -/
  lb : ℕ
  /-- How often key generation draws again for the overlap test. -/
  retries : ℕ
  /-- The length m of the message. -/
  lm : ℕ
  /-- The number of blocks hashed from the tag. -/
  maskBlocks : ℕ
  /-- The number of slots, in all components together. -/
  slots : ℕ
  /-- The length κ of the hash chain. -/
  chainLength : ℕ
  /-- The bounds of the overlap test. -/
  check : OverlapBounds

/-- A message code with a decoder. `Admissible` below says which ones the theorems concern. -/
class Coding where
  /-- The slot that a message selects in each component. -/
  slot : (R : Parameters) → (Fin (R.maskBlocks - R.slots) → Block) → (Fin R.lm → Bit) →
    Fin R.lb → ℕ
  /-- The candidate messages, from the decoding table, the masks and the received bits. The
  specified decoder has one candidate. -/
  list : (R : Parameters) → Table (Fin R.slots) (Fin R.la) → (Fin R.maskBlocks → Block) →
    Table (Fin R.lb) (Fin R.la) → List (Fin R.lm → Bit)
  /-- The message that the decoder returns. It may ask which messages fit the tag. -/
  take : (R : Parameters) → Table (Fin R.slots) (Fin R.la) → (Fin R.maskBlocks → Block) →
    Table (Fin R.lb) (Fin R.la) → ((Fin R.lm → Bit) → Prop) → Fin R.lm → Bit
  /-- A candidate is returned if no other message fits the tag. -/
  sure : ∀ R T g y μ, μ ∈ list R T g y → take R T g y (· = μ) = μ

section
variable (R : Parameters)

/-- The number of blocks from which the vectors of a key are sampled. Each draw starts on a new
block. -/
abbrev Parameters.keyBlocks : ℕ := (R.retries + 1) * blocksFor R.la R.ta

/-- The recipient's vectors `(u, v)`: the first draw that passes the overlap test, or else the
last. -/
protected def Parameters.keyVectors (x : Fin J → Block) : Table (Fin R.la) (Fin R.k1 ⊕ Fin R.k2) :=
  firstPassing (Slots.PassesOverlapTest R.check) fun i : Fin (R.retries + 1) => fun w =>
    vectorOfRanks (Slots.rank (R.k1 + R.k2) R.ta fun p =>
    flat x (1088 * blocksFor R.la R.ta * i + (64 * (w * R.ta) + p))) R.ta

/-- The sender's vectors `(x, w)`. -/
def Parameters.senderVectors (c : Fin J → Block) : Table (Fin R.lb) (Fin R.k2 ⊕ Fin R.k1) :=
  fun j => vectorOfRanks (Slots.rank (R.k2 + R.k1) R.tb fun p => flat c (64 * (j * R.tb) + p)) R.tb

/-- The matrix. Column `c` is the start of stream `c` of the blocks hashed from the seed. -/
def Parameters.A (x : Fin J → Block) : Table (Fin R.k2) (Fin R.k1) :=
  fun r c => flat x (c * ((R.k2 + R.la + 1087) / 1088 * 1088) + r)

/-- Slot string `n` is the start of stream `k1 + n`. -/
def Parameters.slotString (x : Fin J → Block) (n : ℕ) (r : Fin R.k2 ⊕ Fin R.la) : Bit :=
  flat x ((R.k1 + n) * ((R.k2 + R.la + 1087) / 1088 * 1088) + r.elim (·.1) (R.k2 + ·.1))

/-- The paper's map strip, applied to `n` strings of `k + ℓ_A` bits. -/
def Parameters.strip {n : ℕ} (sk : Fin J → Block) (ct : Fin n × (Fin R.k2 ⊕ Fin R.la) → Bit) :
    Table (Fin n) (Fin R.la) := fun j i =>
  ct (j, inr i) + (fun r => ct (j, inl r)) ⬝ᵥ (R.keyVectors sk i ∘ inr)

/-- The decoding table: `strip` of all slot strings. -/
def Parameters.decodingTable {J' : ℕ} (sk : Fin J → Block) (x : Fin J' → Block) :
    Table (Fin R.slots) (Fin R.la) := R.strip sk fun p => R.slotString x p.1 p.2

/-- The blocks hashed from the tag that hold the multipliers and the tie-breaking values. -/
def Parameters.codeBlocks (g : Fin R.maskBlocks → Block) : Fin (R.maskBlocks - R.slots) → Block :=
  fun i => g ⟨R.slots + i, by omega⟩

/-- The number of bits that fill up the last byte of a ciphertext. -/
def Parameters.fillLength : ℕ := (8 - R.la * R.lb % 8) % 8

/-- These bits, taken from the byte of the coins that follows the sender's vectors. -/
protected def Parameters.fillBits (c : Fin J → Block) : Fin R.fillLength → Bit :=
  fun i => flat c (64 * (R.lb * R.tb) + (8 - R.fillLength) + i)

/-- The position at which the mask of slot `n` starts. One block serves eight slots. -/
def maskAt (n : ℕ) : ℕ := (8 * (n / 64) + n % 8) * 1088 + 128 * (n / 8 % 8)

example : maskAt 77 = 13 * 1088 + 8 * 16 := by decide

variable [Coding]

/-- The paper's enc_j(μ): the selected slot string, plus the mask of that slot in the last ℓ_A
bits. -/
def Parameters.encode (x : Fin J → Block) (g : Fin R.maskBlocks → Block) (μ : Fin R.lm → Bit) :
    Table (Fin R.lb) (Fin R.k2 ⊕ Fin R.la) := fun j r =>
  R.slotString x (Coding.slot R (R.codeBlocks g) μ j) r +
    Sum.elim (fun _ => 0) (fun i : Fin R.la =>
    flat g (maskAt (Coding.slot R (R.codeBlocks g) μ j) + i)) r

/-- The encryption scheme of ShannonKEM. -/
def Parameters.encryption : Encryption R.lm where
  matrixBlocks := (R.k1 + R.slots) * ((R.k2 + R.la + 1087) / 1088)
  maskBlocks := R.maskBlocks
  -- Eight bytes for each one in a vector of the sender, and one more byte.
  coinBlocks := R.lb * R.tb / 17 + 1
  chainLength := R.chainLength
  -- Block b of stream c has the number c + 2^32 b.
  blockNumber j := j / ((R.k2 + R.la + 1087) / 1088) + 2 ^ 32 * (j % ((R.k2 + R.la + 1087) / 1088))
  Sk := Fin R.keyBlocks → Block
  Pk := Fin R.la × Fin R.k1
  Ct := Fin R.lb × (Fin R.k2 ⊕ Fin R.la) ⊕ Fin R.fillLength
  -- The syndromes of the recipient's vectors.
  publicKey x sk := fun (i, c) =>
    let e := R.keyVectors sk i
    e (inl c) + (fun r => R.A x r c) ⬝ᵥ (e ∘ inr)
  -- The syndromes of the sender's vectors, under the matrix with the public key appended,
  -- plus the encoded message.
  encrypt x pk g c μ := Sum.elim
    (fun (j, r) =>
      let f := R.senderVectors c j
      Sum.elim (f ∘ inl) (fun _ => 0) r + R.encode x g μ j r +
        (Sum.elim (R.A x) (fun i c => pk (i, c)) r) ⬝ᵥ (f ∘ inr))
    (R.fillBits c)
  decrypt sk x g ct := Coding.take R (R.decodingTable sk x) g (R.strip sk (ct ∘ inl))

end

/-! ## The scheme with the specified message code -/

/-- Parameters with a `k × k` matrix and at most 100 draws for the overlap test. -/
def squareParameters (k ta tb la lb lm jg ns kc : ℕ) (K : OverlapBounds) : Parameters :=
  ⟨k, k, ta, tb, la, lb, 99, lm, jg, ns, kc, K⟩

variable (D : Slots.MessageCode) (k ta tb lm kc : ℕ) (K : OverlapBounds)

/-- The parameters for the message code `D` and a chain of length `kc`. -/
def parametersOf : Parameters :=
  squareParameters k ta tb D.l (D.n * D.G) lm (2 ^ D.b * (D.n * D.G) + D.n) (2 ^ D.b * (D.n * D.G)) kc K

/-- The strings of 128 bits that the message code reads from the blocks hashed from the tag. -/
def streams (g : Fin (2 ^ D.b * (D.n * D.G) + D.n) → Block) : ℕ → ℕ → Bit :=
  D.read fun s x => flat g ((if s < 2 ^ D.b * (D.n * D.G) then maskAt s else s * 1088) + x)

/-- The decoding table, looked up by slot number. -/
def tableLines {n l : ℕ} (T : Table (Fin n) (Fin l)) : ℕ → ℕ → Bit :=
  fun s x => flat T (s * l + x)

/-- `C` selects the specified slots, and a decodable message is always among its candidates. -/
def Admissible (C : Coding) : Prop :=
  let R := parametersOf D k ta tb lm kc K
  (∀ g μ j, C.slot R (R.codeBlocks g) μ j = D.selectedSlot (streams D g) μ j) ∧ ∀ T g y μ,
    D.Decodable (streams D g) (tableLines T) (flat y) μ → μ ∈ C.list R T g y

end ShannonKEM.Scheme
