import ShannonKEM.Definitions.Parameters
import ShannonKEM.Definitions.Programs
import ShannonKEM.Definitions.Sampler
/-!
# ShannonKEM

KeyGen, Encaps and Decaps, as in the figure of the paper's section "The scheme in full".
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum
open scoped Matrix

/-- `n` bits of a stream, from position `start` on. -/
def slice {n : ℕ} (x : ℕ → Bit) (start : ℕ) : Bits (Fin n) := fun i => x (start + i)

/-- Seeds and pre-keys have 320 bits. -/
abbrev Seed : Type := Bits (Fin 320)

/-- A key pair grows from 384 random bits. -/
abbrev MasterSeed : Type := Bits (Fin 384)

/-- The syndrome `(u, 0) + C v` of the vector `e = (u, v)`. -/
def syndrome {α β : Type} [Fintype α] (C : Matrix (α ⊕ β) α Bit) (e : Bits (α ⊕ α)) : Bits (α ⊕ β) :=
  (e ∘ inl ⧺ 0) + C *ᵥ (e ∘ inr)

namespace Params
variable (P : Params)

/-! ## The hash function -/

/-- What the sender draws: a salt, and then the message. -/
abbrev Point : Type := Bits (Fin 256 ⊕ Fin P.m)

/-- The positions of a hash input: a prefix, a seed, a link of the chain, and a point. -/
abbrev HashInput : Type := ((Fin 64 ⊕ Fin 320) ⊕ Fin 256) ⊕ Fin 256 ⊕ Fin P.m

/-- A hash function returns one block of SHAKE256's size. In the games it is drawn uniformly. -/
abbrev Hash : Type := Bits P.HashInput → Bits (Fin 1088)

variable {P}

/-- A hash input. Its prefix has one byte for the use and seven for the number of the block. -/
def hashInput (use block : ℕ) (seed : Seed) (link : Bits (Fin 256)) (x : P.Point) :
    Bits P.HashInput :=
  (((fun i : Fin 64 => if (use + 256 * block).testBit i then 1 else 0) ⧺ seed) ⧺ link) ⧺ x

variable (H : P.Hash)

/-- The blocks 0, 1, 2, ... for one input. -/
def stream (use : ℕ) (seed : Seed) (link : Bits (Fin 256)) (x : P.Point) : ℕ → Bit :=
  fun p => bitAt (H (hashInput use (p / 1088) seed link x)) (p % 1088)

/-- The stream for an input of 640 bits. -/
def stream640 (use : ℕ) (x : Bits (Fin 640)) : ℕ → Bit :=
  stream H use (slice (bitAt x) 0) 0 (slice (bitAt x) 320 ⧺ slice (bitAt x) 576)

/-- The row generator. Rows `0, ..., k - 1` form the matrix, and the others are the slot strings. -/
def row (seed : Seed) (i : ℕ) : Bits (Fin P.k ⊕ Fin P.ℓA) :=
  let x p := bitAt (H (hashInput 1 (i + 2 ^ 32 * (p / 1088)) seed 0 0)) (p % 1088)
  slice x 0 ⧺ slice x P.k

/-- The matrix `A`. -/
def matrix (seed : Seed) : Matrix (Fin P.k) (Fin P.k) Bit := .of fun i => row H seed i ∘ inl

/-! ## Keys -/

variable (P)

/-- A secret vector `(u, v)`. -/
abbrev SecretVector : Type := Bits (Fin P.k ⊕ Fin P.k)

/-- `ℓ` vectors of weight `t`, sampled from a stream from position `start` on. -/
def sample {ℓ : ℕ} (x : ℕ → Bit) (start : ℕ) : Fin ℓ → P.SecretVector :=
  Slots.sampleVectors P.k ℓ P.t (slice x start)

/-- The positions of a public key: the seed of the matrix, and ℓ_A syndromes. -/
abbrev KeyPosition : Type := Fin 320 ⊕ Fin P.ℓA × Fin P.k

abbrev PublicKey : Type := Bits P.KeyPosition

/-- The seed of the matrix, the recipient's vectors, and the secret for implicit rejection. -/
structure SecretKey where
  seed : Seed
  vectors : Fin P.ℓA → P.SecretVector
  ζ : Seed

variable {P}

/-- **KeyGen** keeps the first of 100 candidates that passes the overlap test, if there is one. -/
def keyGen (s₀ : MasterSeed) : Option P.SecretKey :=
  let master := stream H 3 (slice (bitAt s₀) 0) (slice (bitAt s₀) 320) 0
  let out := stream640 H 4 (slice master 0)
  let candidates := (List.range 100).map fun r =>
    P.sample out (1088 * (1 + r * Scheme.blocksFor P.ℓA P.t))
  (candidates.find? (Slots.PassesOverlapTest P.overlap ·)).map fun vectors =>
    { seed := slice out 0, vectors, ζ := slice master 640 }

/-- The public key consists of the seed and the syndromes `y_i = u_i + A v_i`. -/
def publicKey (sk : P.SecretKey) : P.PublicKey :=
  sk.seed ⧺ fun (i, c) => sk.vectors i (inl c) + (matrix H sk.seed *ᵥ (sk.vectors i ∘ inr)) c

/-! ## Encryption -/

/-- 208 bits of a block, from position `start` on, followed by zeros. -/
def piece (start : ℕ) (block : Bits (Fin 1088)) : Bits (Fin 256) :=
  fun i => if i.1 < 208 then bitAt block (start + i) else 0

/-- The links of the hash chain. -/
def link (seed : Seed) (x : P.Point) : ℕ → Bits (Fin 256)
  | 0 => 0
  | j + 1 => piece 0 (H (hashInput 6 j seed (link seed x j) x))

/-- The sum of the shares, one from each of the κ steps of the chain. -/
def chainSum (seed : Seed) (x : P.Point) : Bits (Fin 256) :=
  ∑ j ∈ Finset.range P.κ, piece 208 (H (hashInput 6 j seed (link H seed x j) x))

/-- The sender's randomness: the pre-key, the tag, and the bits from which it samples its vectors. -/
def coins (seed : Seed) (x : P.Point) : ℕ → Bit := stream H 5 seed (chainSum H seed x) x

/-- The masks of the slots, and then the values for the inner blocks, hashed from the tag. One block
of hash output serves eight slots. -/
def masks (tag : Bits (Fin 1856)) : ℕ → ℕ → Bit :=
  P.code.read fun s => slice (stream640 H 2 (slice (bitAt tag) 0))
    (if s.1 < P.slots then (8 * (s.1 / 64) + s.1 % 8) * 1088 + 128 * (s.1 / 8 % 8) else s.1 * 1088)

/-- The mask of a slot is zero in its first `k` bits. -/
def mask (tag : Bits (Fin 1856)) (slot : ℕ) : Bits (Fin P.k ⊕ Fin P.ℓA) :=
  0 ⧺ slice (masks H tag slot) 0

/-- The matrix `Â`: the transpose of `A`, with the syndromes of the public key as further rows. -/
def extendedMatrix (pk : P.PublicKey) : Matrix (Fin P.k ⊕ Fin P.ℓA) (Fin P.k) Bit :=
  .fromRows (matrix H (pk ∘ inl))ᵀ (.of fun i c => pk (inr (i, c)))

variable (P)

/-- The number of random bits that fill up the last byte of a ciphertext. The three parameter sets need
none. -/
abbrev fill : ℕ := (8 - P.ℓA * P.ℓB % 8) % 8

/-- The positions of a ciphertext: the salt, the tag, ℓ_B components, and the filling. -/
abbrev CiphertextPosition : Type :=
  Fin 256 ⊕ Fin 1856 ⊕ Fin P.ℓB × (Fin P.k ⊕ Fin P.ℓA) ⊕ Fin P.fill

abbrev Ciphertext : Type := Bits P.CiphertextPosition

variable {P}

def saltOf (ct : P.Ciphertext) : Bits (Fin 256) := fun i => ct (inl i)
def tagOf (ct : P.Ciphertext) : Bits (Fin 1856) := fun i => ct (inr (inl i))
def component (ct : P.Ciphertext) (j : Fin P.ℓB) : Bits (Fin P.k ⊕ Fin P.ℓA) :=
  fun i => ct (inr (inr (inl (j, i))))

/-- The core ciphertext for the salt and message `x`, given the sender's randomness. Component `j` is
a syndrome, plus the string and the mask of the slot that the message selects. -/
def encryptWith (pk : P.PublicKey) (x : P.Point) (coins : ℕ → Bit) : P.Ciphertext :=
  let tag := slice coins 320
  let z (j : Fin P.ℓB) : Bits (Fin P.k ⊕ Fin P.ℓA) :=
    let slot := P.code.selectedSlot (masks H tag) (x ∘ inr) j
    syndrome (extendedMatrix H pk) (P.sample coins 2176 j) +
      (row H (pk ∘ inl) (P.k + slot) + mask H tag slot)
  x ∘ inl ⧺ tag ⧺ (fun (j, i) => z j i) ⧺ slice coins (2176 + 64 * (P.ℓB * P.t) + (8 - P.fill))

/-- **Encrypt** hashes its randomness from the salt and the message. -/
def encrypt (pk : P.PublicKey) (x : P.Point) : P.Ciphertext :=
  encryptWith H pk x (coins H (pk ∘ inl) x)

/-- The pre-key. -/
def preKey (pk : P.PublicKey) (x : P.Point) : Seed := slice (coins H (pk ∘ inl) x) 0

/-- The map `strip`, which leaves only the noise bits of a syndrome of the sender. -/
def strip (sk : P.SecretKey) (z : Bits (Fin P.k ⊕ Fin P.ℓA)) : Bits (Fin P.ℓA) :=
  fun i => z (inr i) + (z ∘ inl) ⬝ᵥ (sk.vectors i ∘ inr)

/-! ## The KEM -/

/-- The parts of the scheme that the theorems leave free. -/
structure Implementation (P : Params) where
  /-- The message decoder reads the masks, the decoding table and the received bits. -/
  decode : (masks table : ℕ → ℕ → Bit) → (received : ℕ → Bit) → Bits (Fin P.m)
  /-- It returns every decodable message. The specified decoder does (`DecoderIsAdmissible`). -/
  admissible : ∀ W T y μ, P.code.Decodable W T y μ → decode W T y = μ
  /-- The hash of the public key is any circuit. -/
  pkh : Circuit P.KeyPosition (Fin 512)
  /-- So is the digest of `pkh` and a ciphertext. -/
  digest : Circuit (Fin 512 ⊕ P.CiphertextPosition) (Fin 448)
  /-- The gates of these two circuits, and 512 more for Relabel. -/
  small : pkh.cost + digest.cost + 512 ≤ P.digestGates

namespace Implementation
variable (X : P.Implementation) (H : P.Hash)

/-- **Relabel** adds `pkh` to the last 64 bytes of the tag. It is its own inverse. -/
def relabel (pk : P.PublicKey) (ct : P.Ciphertext) : P.Ciphertext :=
  let pad : P.Ciphertext :=
    0 ⧺ (fun i => if i.1 < 1344 then 0 else bitAt (X.pkh.eval pk) (i.1 - 1344)) ⧺ 0
  ct + pad

/-- **Derive**: the shared key is the hash of the pre-key, the salt and the digest. The digest is
spread over the free fields of the hash input. -/
def derive (pk : P.PublicKey) (preKey : Seed) (ct : P.Ciphertext) : Bits (Fin P.keyLength) :=
  let d := bitAt (X.digest.eval (X.pkh.eval pk ⧺ ct))
  slice (bitAt (H (hashInput 20 (toNumber (fun i => d (P.m + 256 + i)) 56) preKey (slice d P.m)
    (saltOf ct ⧺ slice d 0)))) 0

/-- **Encaps**, for the random salt and message `x`, returns a ciphertext and a shared key. -/
def encaps (pk : P.PublicKey) (x : P.Point) : P.Ciphertext × Bits (Fin P.keyLength) :=
  (X.relabel pk (encrypt H pk x), X.derive H pk (preKey H pk x) (encrypt H pk x))

/-- The message that the recipient decodes from a core ciphertext. -/
def decrypt (sk : P.SecretKey) (ct : P.Ciphertext) : Bits (Fin P.m) :=
  let table (s : Fin P.slots) := strip sk (row H sk.seed (P.k + s))
  X.decode (masks H (tagOf ct)) (fun s i => flat table (s * P.ℓA + i))
    (flat fun j => strip sk (component ct j))

/-- Decrypt, encrypt again and compare. The result is the pre-key, if the ciphertext is valid. -/
def recover (sk : P.SecretKey) (ct : P.Ciphertext) : Option Seed :=
  let x := saltOf ct ⧺ X.decrypt H sk ct
  if encrypt H (publicKey H sk) x = ct then some (preKey H (publicKey H sk) x) else none

/-- **Decaps** uses ζ in place of the pre-key if the ciphertext is not valid. -/
def decaps (sk : P.SecretKey) (ct : P.Ciphertext) : Bits (Fin P.keyLength) :=
  let core := X.relabel (publicKey H sk) ct
  X.derive H (publicKey H sk) ((X.recover H sk core).getD sk.ζ) core

end Implementation
end Params
end ShannonKEM.KEM
