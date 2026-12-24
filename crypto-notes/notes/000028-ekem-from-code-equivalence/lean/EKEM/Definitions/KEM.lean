import EKEM.Definitions.Encodings
import EKEM.Definitions.Security

/-! # The hash functions and the algorithms of eKEM (Sections 7.3 and 7.4) -/

noncomputable section
namespace EKEM
open Matrix Finset
variable (H : Hash)

/-! ## Six functions from one hash function -/

/-- The string `[j, x]` of 128 bytes. Its first 15 bytes spell `eKEM-code-equiv`. -/
def header (j : ℕ) (x : List Bool) : List Bool :=
  first (8 * 128) <| padded <|
    [101, 75, 69, 77, 45, 99, 111, 100, 101, 45, 101, 113, 117, 105, 118].flatMap (binary 8) ++ binary 8 j ++ setByte ++ x

/-- `Stream_j(x)`. -/
def stream (j : ℕ) (x : List Bool) (i : ℕ) : Bool := H (header j (x ++ binary 64 (i / (8 * 136)))) (i % (8 * 136))

/-- `Tree_j(x, y)` hashes `y` in 64 pieces. -/
def tree (j : ℕ) (x y : List Bool) : List Bool :=
  let size := (padTo 512 y).length / 64
  (List.range 64).flatMap fun i =>
    first (8 * 272) (H (header j (x ++ binary 8 i) ++ first size fun l => padded y (size * i + l)))

/-- The paper's `id'`. -/
def longId (pk : PublicKey) : List Bool := first (8 * 64) (H (header 7 [] ++ tree H 8 [] pk.encode))

/-- `Id(pk)`. -/
def keyId (pk : PublicKey) : List Bool := (longId H pk).take (8 * 32)

/-- `Digest(pk, ct)`. -/
def digest (pk : PublicKey) (ct : List Bool) : List Bool :=
  first (8 * 272) (H (header 11 (longId H pk) ++ tree H 16 (keyId H pk) ct))

/-- `Tag(id, K)`. -/
def tagOf (pk : PublicKey) (K : Message) : List Bool := first (8 * 272) (H (header 12 (keyId H pk ++ encodeMessage K)))

/-- `KDF(id, K, Digest(pk, ct))`. -/
def sharedKey (pk : PublicKey) (K : Message) (ct : List Bool) : List Bool :=
  first (8 * 64) (H (header 4 (keyId H pk ++ encodeMessage K) ++ digest H pk ct))

/-- Reads `n` big-endian integers of 46 bytes, and keeps the half of the positions with the largest ones. -/
def readHalf (s : ℕ → Bool) : Finset (Fin n) :=
  let value (i : Fin n) := number (first (8 * 46) fun b => s (8 * (46 * i + (45 - b / 8)) + b % 8))
  {i | #{j | value i < value j ∨ value i = value j ∧ i < j} < half}

/-- `Coins(id, K)` gives Bob's halves `(J, I)`. -/
def coins (pk : PublicKey) (K : Message) : Finset (Fin n) × Finset (Fin n) :=
  let s := stream H 3 (keyId H pk ++ encodeMessage K)
  (readHalf s, readHalf fun i => s (8 * 46 * n + i))

/-- The number of two-byte integers that `expand` reads: ⌈1.3 l⌉ + 4096, where it needs l = 14 661 219 triples. -/
irreducible_def samples : ℕ := 19063681

/-- Rejection sampling. Each integer below 37³ gives three symbols. -/
def readSymbols (s : ℕ → Bool) : List F :=
  (((List.range samples).map fun i => number (first 16 fun b => s (16 * i + b))).filter (· < 37 ^ 3)).flatMap
    fun x : ℕ => [(x : F), (x / 37 : ℕ), (x / 37 ^ 2 : ℕ)]

/-- A skew-symmetric matrix whose lower right `w × w` submatrix is zero. -/
def Admissible (T : Matrix (Fin R) (Fin R) F) : Prop := Tᵀ = -T ∧ ∀ i j : Fin w, T (i.natAdd _) (j.natAdd _) = 0

/-- The symbols fill the first `half + w` rows of `T` above the diagonal, and then `t`. There may be too few. -/
def readMatrix (s : ℕ → Bool) : Option (Matrix (Fin R) (Fin R) F × (Fin R → F)) :=
  solution fun (T, t) => Admissible T ∧
    (List.finRange (half + w)).flatMap (fun i => entries (T (i.castAdd w)) {j | i.castAdd w < j}) ++ .ofFn t <+:
      readSymbols s

/-- `Expand(σ)` gives the first code of a public key, with its pad. -/
def expand (seed : List Bool) : Option Padded := (readMatrix (H (header 9 seed))).map fun (T, t) => graph T t

/-! ## The algorithms -/

/-- Key generation, given its random choices. -/
def keyGenWith (seed : List Bool) (g : Mask n) : Option SecretKey := do
  makeKey seed (← expand H seed) g

/-- The deterministic encryption `Enc`. -/
def encrypt (pk : PublicKey) (K : Message) : Option (List Bool) := do
  let S ← makeSpaces (← expand H pk.seed) (graph pk.T pk.t) (coins H pk K).1 (coins H pk K).2 K
  return S.encode ++ tagOf H pk K

/-- Encapsulation, given its random message. -/
def encapsWith (publicKey : List Bool) (K : Message) : Option (List Bool × List Bool) := do
  let pk ← decodeKey publicKey
  let ct ← encrypt H pk K
  return (ct, sharedKey H pk K ct)

/-- Decapsulation takes the first candidate with the right tag, and encrypts it again. -/
def decaps (sk : SecretKey) (ct : List Bool) : Option (List Bool) := do
  let (S, tag) ← decodeCiphertext ct
  let K ← (S.candidates sk.a).find? fun K => tagOf H sk.pk K = tag
  if encrypt H sk.pk K = some ct then some (sharedKey H sk.pk K ct) else none

/-- The key encapsulation mechanism. -/
def eKEM : HashedKEM where
  Secret := SecretKey
  keyGen H := (randomString 512).bind fun seed => law fun g => (keyGenWith H seed g).map fun sk => (sk.pk.encode, sk)
  encaps H pk := law (encapsWith H pk)
  decaps := decaps

end EKEM
