import EitherKEM.Definitions.Parameters
import Shared.Complexity.Bits.Binary
/-!
# Encryption from LWE (Sections 7 and 8)

Everything is derived from streams of the hash function, as in Section 8. The identifiers of the parameter set are
constant, and are left out. `slice x p` takes as many bits of the stream `x`, from position `p` on, as its type asks
for.

Numbers are written lowest bit first. In the shared library, `binDigit n i` is digit `i` of `n`, `bin k n` is the string
of its first `k` digits, and `num x` is the number with the digits `x`.
-/
noncomputable section
namespace EitherKEM
open Sum Matrix ShannonKEM.KEM
open Complexity (bin binDigit num)
open ShannonKEM (Bit Bits bitAt)
open OneInstance (Zq ℓB)

/-! ## Residues and streams -/

variable {ι : Type} {k : ℕ}

/-- A residue modulo 8191 is written in 13 bits. -/
def pack (y : ι → Zq) : Bits (ι × Fin 13) := fun (i, b) => binDigit (y i).val b

/-- The number 8191 is read as 0. -/
def unpack (x : Bits (ι × Fin 13)) (i : ι) : Zq := num fun b => x (i, b)

/-- Concatenation of strings whose positions are numbered. -/
scoped infixl:65 " ∥ " => Fin.append

/-- An input of the hash function: one byte for the domain, the string `s`, and the number of a block. -/
def hashInput {P : Params} (domain : ℕ) (s : Bits (Fin k)) (block : ℕ) : Bits P.HashInput :=
  let x p := if p < 8 then binDigit domain p else if p < 8 + k then bitAt s (p - 8) else binDigit block (p - (8 + k))
  ((slice x 0 ⧺ slice x 64) ⧺ slice x 384) ⧺ slice x 640 ⧺ slice x 896

/-- The stream X(domain, s), in blocks of 136 bytes. The Lean model of ShannonKEM uses the domains 1 to 6 and 20. -/
def stream {P : Params} (H : P.Hash) (domain : ℕ) (s : Bits (Fin k)) (p : ℕ) : Bit :=
  bitAt (H (hashInput domain s (p / 1088))) (p % 1088)

/-! ## The matrix and the secret vectors -/

/-- The first `n` numbers are a column. Each 8191 among them is replaced by the next spare number, or by 0 if none
is left. -/
def column (n : ℕ) (numbers : List ℕ) (i : Fin n) : ℕ :=
  let spare := (numbers.drop n).filter (· ≠ 8191)
  if numbers.getD i 0 = 8191 then spare.getD ((numbers.take i).count 8191) 0 else numbers.getD i 0

/-- Put the entries of `list` in the two low bits of the numbers `r`, sort, and read the entries back.
Entry `p` is negated if `r p` is odd. -/
def shuffled (list : List ℕ) (r : Fin k → ℕ) (p : Fin k) : ℤ :=
  let sorted := (List.ofFn fun p => r p / 4 * 4 + list.getD p 0).mergeSort
  (-1) ^ r p * (sorted.getD p 0 % 4 : ℕ)

namespace Level
variable (L : Level)

abbrev SquareMatrix : Type := Matrix (Fin L.n) (Fin L.n) Zq

/-- The matrix `A`. Every two bytes of the stream for a column give a number of 13 bits, so a block gives 68. -/
def matrix (H : L.Hash) (seed : Seed) : L.SquareMatrix := .of fun i j =>
  let x := stream H 58 (seed ∥ bin 32 j)
  column L.n (.ofFn fun p : Fin (68 * L.blocks) => num (slice x (16 * p) : Bits (Fin 13))) i

/-- A secret vector `(u, v)` or `(x, w)`: two vectors of `n` residues. -/
abbrev SecretVector : Type := Fin L.n ⊕ Fin L.n → Zq

/-- The `8 n` random bytes for one secret vector. -/
abbrev SampleCoins : Type := Fin (L.n + L.n) → Bits (Fin 32)

/-- **Sample** shuffles the list of Definition 7.1 and chooses signs. -/
def sample (r : L.SampleCoins) : L.SecretVector := fun p => shuffled L.lwe.L (num ∘ r) (finSumFinEquiv p)

/-- `ℓ` secret vectors, sampled from a stream from position `start` on. -/
def secretVectors {ℓ : ℕ} (x : ℕ → Bit) (start : ℕ) (i : Fin ℓ) : L.SecretVector :=
  L.sample fun p => slice x (start + 32 * (p + (L.n + L.n) * i))

/-! ## Construction 7.2 -/

/-- A message has one bit for each pair of secret vectors, one from each party. -/
abbrev Message : Type := Bits (Fin ℓB × Fin L.ℓA)

/-- The positions of the residues in a body: the vectors `z j` and `b j`. -/
abbrev BodyPosition : Type := Fin ℓB × (Fin L.n ⊕ Fin L.ℓA)

/-- The recipient's syndromes `y i = u i + A v i`. -/
def syndromes (A : L.SquareMatrix) (e : Fin L.ℓA → L.SecretVector) : Fin L.ℓA × Fin L.n → Zq :=
  fun (i, r) => (e i ∘ inl + A *ᵥ (e i ∘ inr)) r

/-- The body consists of all `z j = x j + Aᵀ w j` and `b j i = ⟨y i, w j⟩ + 4096 μ j i`. -/
def body (A : L.SquareMatrix) (y : Fin L.ℓA × Fin L.n → Zq) (f : Fin ℓB → L.SecretVector) (μ : L.Message) :
    L.BodyPosition → Zq
  | (j, inl r) => (f j ∘ inl + Aᵀ *ᵥ (f j ∘ inr)) r
  | (j, inr i) => (fun r => y (i, r)) ⬝ᵥ (f j ∘ inr) + if μ (j, i) = 1 then 4096 else 0

/-- The recipient decodes a 1 if `b j i - ⟨z j, v i⟩` is nearer to half of the modulus than to 0. -/
def decode (e : Fin L.ℓA → L.SecretVector) (c : L.BodyPosition → Zq) : L.Message := fun (j, i) =>
  if (c (j, inr i) - (fun r => c (j, inl r)) ⬝ᵥ (e i ∘ inr)).val ∈ Finset.Icc 2048 6143 then 1 else 0

/-! ## Keys and encryption (Figure 2) -/

/-- What the recipient derives from its seed. -/
structure ExpandedKey where
  seed : Seed
  vectors : Fin L.ℓA → L.SecretVector
  ζ : Seed

/-- The seed gives a key seed `a` and ζ. The key seed gives the matrix seed and the secret vectors. -/
def expand (H : L.Hash) (σ : MasterSeed) : L.ExpandedKey :=
  let a : Bits (Fin 640) := slice (stream H 53 σ) 0
  { ζ := slice (stream H 53 σ) 640, seed := slice (stream H 48 a) 0, vectors := L.secretVectors (stream H 48 a) 1088 }

/-- The positions of a public key: the matrix seed and the syndromes. -/
abbrev KeyPosition₂ : Type := Fin 320 ⊕ (Fin L.ℓA × Fin L.n) × Fin 13

def publicKey (H : L.Hash) (sk : L.ExpandedKey) : Bits L.KeyPosition₂ :=
  sk.seed ⧺ pack (L.syndromes (L.matrix H sk.seed) sk.vectors)

/-- The positions of what the sender draws: a salt and a message. -/
abbrev PointPosition : Type := Fin 320 ⊕ Fin ℓB × Fin L.ℓA

abbrev Point : Type := Bits L.PointPosition

/-- The sender's randomness: a pre-key of 40 bytes, a tag of 232 bytes, and then the bytes for its secret vectors. -/
def coins (H : L.Hash) (seed : Seed) (x : L.Point) : ℕ → Bit :=
  stream H 49 (seed ∥ x ∘ inl ∥ x ∘ inr ∘ finProdFinEquiv.symm)

/-- The positions of a ciphertext: the salt, the tag and the body. -/
abbrev CiphertextPosition₂ : Type := Fin 320 ⊕ Fin 1856 ⊕ L.BodyPosition × Fin 13

/-- **Encrypt** returns the pre-key and the core ciphertext for the salt and the message `x`. -/
def encrypt (H : L.Hash) (pk : Bits L.KeyPosition₂) (x : L.Point) : Seed × Bits L.CiphertextPosition₂ :=
  let coins := L.coins H (pk ∘ inl) x
  let body := L.body (L.matrix H (pk ∘ inl)) (unpack (pk ∘ inr)) (L.secretVectors coins 2176) (x ∘ inr)
  (slice coins 0, x ∘ inl ⧺ slice coins 320 ⧺ pack body)

/-- The salt of a core ciphertext, and the message that the recipient decodes from it. -/
def decrypt (sk : L.ExpandedKey) (core : Bits L.CiphertextPosition₂) : L.Point :=
  core ∘ inl ⧺ L.decode sk.vectors (unpack (core ∘ inr ∘ inr))

end Level
end EitherKEM
