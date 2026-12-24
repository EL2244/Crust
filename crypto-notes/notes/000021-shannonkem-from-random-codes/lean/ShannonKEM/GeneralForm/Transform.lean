import ShannonKEM.GeneralForm.Decoding
/-!
# The transform and the hash chain

This file turns an encryption scheme into a KEM. The sender hashes a salt and a message, through a
long chain, to a pre-key, a tag and its coins. The recipient decrypts, encrypts again and compares.
If the ciphertexts differ, it uses a secret `z` (the paper's ζ) in place of the pre-key.

Throughout, `lm` is the length of the message, the paper's m.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {lm : ℕ}

/-! ## The hash function -/

/-- A string of 40 bytes, such as a seed or a pre-key. -/
abbrev Bytes40 : Type := Fin 320 → Bit

/-- The positions of what the sender draws: a salt of 32 bytes, and then the message. -/
abbrev SaltAndMessage (lm : ℕ) : Type := Fin 256 ⊕ Fin lm

/-- The positions of a hash input: a prefix of 8 bytes, fields of 40 and 32 bytes, and a field as
long as the salt and the message. -/
abbrev HashInput (lm : ℕ) : Type := ((Fin 64 ⊕ Fin 320) ⊕ Fin 256) ⊕ SaltAndMessage lm

/-- One block of hash output, 136 bytes. -/
abbrev Block : Type := Fin 1088 → Bit

/-- A hash function. In the games it is drawn uniformly. -/
abbrev Hash (lm : ℕ) : Type := (HashInput lm → Bit) → Block

/-- The prefix: one byte `d` for the use, and seven for the number `j` of the block. -/
def prefixBits (d j : ℕ) : Fin 64 → Bit := fun i => if (d + 256 * j).testBit i then 1 else 0

/-- A hash input from its fields. -/
def hashInput (d j : ℕ) (id : Bytes40) (v : Fin 256 → Bit) (w : SaltAndMessage lm → Bit) :
    HashInput lm → Bit := Sum.elim (Sum.elim (Sum.elim (prefixBits d j) id) v) w

/-- The first three fields of an input whose third field is zero. -/
def streamLabel (d j : ℕ) (id : Bytes40) : (Fin 64 ⊕ Fin 320) ⊕ Fin 256 → Bit :=
  Sum.elim (Sum.elim (prefixBits d j) id) fun _ => 0

/-- The first `n` blocks of output for the use `d` and the input `id`, `w`. -/
def hashStream (H : Hash lm) (d n : ℕ) (id : Bytes40) (w : SaltAndMessage lm → Bit) :
    Fin n → Block := fun j => H (Sum.elim (streamLabel d j id) w)

/-- 40 bytes, followed by zeros. -/
def zeroPad (v : Bytes40) : SaltAndMessage lm → Bit :=
  Sum.elim (fun i => bitAt v i) fun i => bitAt v (256 + i)

/-- The first 40 bytes of a block. -/
def first40 (b : Block) : Bytes40 := fun i => b ⟨i, by omega⟩

/-- The other 96 bytes of a block. -/
def tag (b : Block) : Fin 768 → Bit := fun i => b ⟨320 + i, by omega⟩

/-! ## The hash chain -/

/-- The 26 bytes of a block from bit `p` on, followed by zeros. -/
def piece (p : ℕ) (b : Block) : Fin 256 → Bit := fun i => if i.1 < 208 then bitAt b (p + i) else 0

/-- Link `j` of the chain for the seed `id` and the salt and message `w`. -/
def link (H : Hash lm) (id : Bytes40) (w : SaltAndMessage lm → Bit) : ℕ → Fin 256 → Bit
  | 0 => fun _ => 0
  | j + 1 => piece 0 (H (hashInput 6 j id (link H id w j) w))

/-- The bitwise sum of the first `j` shares of the chain. -/
def chainSum (H : Hash lm) (id : Bytes40) (w : SaltAndMessage lm → Bit) : ℕ → Fin 256 → Bit
  | 0 => fun _ => 0
  | j + 1 => fun i => chainSum H id w j i + piece 208 (H (hashInput 6 j id (link H id w j) w)) i

/-! ## Encryption, and encrypting again -/

/-- An encryption scheme whose random inputs are blocks of hash output. -/
structure Encryption (lm : ℕ) where
  /-- The number of blocks hashed from the seed: the matrix and the slot strings. -/
  matrixBlocks : ℕ
  /-- The number of blocks hashed from the tag. -/
  maskBlocks : ℕ
  /-- The number of blocks of the sender's coins. -/
  coinBlocks : ℕ
  /-- The length κ of the hash chain. -/
  chainLength : ℕ
  /-- The number under which each block of the matrix is hashed. -/
  blockNumber : Fin matrixBlocks → ℕ
  /-- The secret keys. -/
  Sk : Type
  /-- The positions of a public key, without the seed. -/
  Pk : Type
  /-- The positions of a ciphertext. -/
  Ct : Type
  /-- From the matrix and the secret key. -/
  publicKey : (Fin matrixBlocks → Block) → Sk → Pk → Bit
  /-- From the matrix, the public key, the masks, the coins and the message. -/
  encrypt : (Fin matrixBlocks → Block) → (Pk → Bit) → (Fin maskBlocks → Block) →
    (Fin coinBlocks → Block) → (Fin lm → Bit) → Ct → Bit
  /-- From the secret key, the matrix, the masks and the ciphertext. The last argument says which
  messages fit the tag. It allows list decoders, and the specified decoder does not use it. -/
  decrypt : Sk → (Fin matrixBlocks → Block) → (Fin maskBlocks → Block) → (Ct → Bit) →
    ((Fin lm → Bit) → Prop) → Fin lm → Bit

section
variable (P : Encryption lm) (H : Hash lm)

/-- One more block of the coins is sent as it is. This makes the tag 232 bytes long. -/
def Encryption.withLongTag : Encryption lm :=
  ⟨P.matrixBlocks, P.maskBlocks, P.coinBlocks + 1, P.chainLength, P.blockNumber, P.Sk, P.Pk,
    Fin 1088 ⊕ P.Ct, P.publicKey,
  fun x pk g c μ => Sum.elim (c 0) (P.encrypt x pk g (fun j => c j.succ) μ), fun sk x g ct =>
    P.decrypt sk x g (ct ∘ inr)⟩

/-- The positions of a whole ciphertext: the salt, the first 96 bytes of the tag, and the rest. -/
abbrev Encryption.Ciphertext : Type := (Fin 256 ⊕ Fin 768) ⊕ P.Ct

/-- The blocks hashed from the seed. -/
def Encryption.matrix (seed : Bytes40) : Fin P.matrixBlocks → Block :=
  fun j => H (Sum.elim (streamLabel 1 (P.blockNumber j) seed) fun _ => 0)

/-- The blocks hashed from the first 80 bytes of the tag. -/
def Encryption.masks (t : Fin 768 → Bit) : Fin P.maskBlocks → Block :=
  hashStream H 2 P.maskBlocks (fun i => t ⟨i, by omega⟩) (zeroPad fun i => t ⟨320 + i, by omega⟩)

/-- The hash of the seed, the salt, the message and the sum of the whole chain. Block 0 holds the
pre-key and the start of the tag. -/
def Encryption.coins (seed : Bytes40) (w : SaltAndMessage lm → Bit) :
    Fin (P.coinBlocks + 1) → Block :=
  fun j => H (hashInput 5 j seed (chainSum H seed w P.chainLength) w)

/-- The ciphertext for the coins `z`. With `z = P.coins H seed w` this is the paper's Encrypt. -/
def Encryption.encryptWith (seed : Bytes40) (pk : P.Pk → Bit) (z : Fin (P.coinBlocks + 1) → Block)
    (w : SaltAndMessage lm → Bit) : P.Ciphertext → Bit :=
  Sum.elim (Sum.elim (w ∘ inl) (tag (z 0)))
    (P.encrypt (P.matrix H seed) pk (P.masks H (tag (z 0))) (fun j => z j.succ) (w ∘ inr))

/-- Decrypt, encrypt again and compare. The result is a bit 1 and the pre-key, or all zeros. -/
def Encryption.decryptAndCheck (seed : Bytes40) (sk : P.Sk) (ct : P.Ciphertext → Bit) :
    Option (Fin 320) → Bit :=
  let w := Sum.elim ((ct ∘ inl) ∘ inl)
    (P.decrypt sk (P.matrix H seed) (P.masks H ((ct ∘ inl) ∘ inr)) (ct ∘ inr) fun μ =>
    tag (P.coins H seed (Sum.elim ((ct ∘ inl) ∘ inl) μ) 0) = (ct ∘ inl) ∘ inr)
  if P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w = ct then fun o =>
    o.elim 1 (first40 (P.coins H seed w 0)) else fun _ => 0

/-- The probability, over uniform masks and coins, that decryption does not return the message `m`,
if `m` is the only message that fits the tag. -/
def Encryption.failureProb (sk : P.Sk) (A : Fin P.matrixBlocks → Block) (m : Fin lm → Bit) : ℚ :=
  avg fun g => Pr fun c => P.decrypt sk A g (P.encrypt A (P.publicKey A sk) g c m) (· = m) ≠ m

/-- Among `U` independent keys, the largest failure probability, over all matrices and messages, has
mean at most `δ`. -/
def Encryption.WorstKeyFailure (U : ℕ) (δ : ℚ) : Prop :=
  ∃ D : (Fin U → P.Sk) → ℚ, (∀ sk, 0 ≤ D sk) ∧ (∀ sk u A m, P.failureProb (sk u) A m ≤ D sk) ∧
    avg D ≤ δ

end

/-! ## The KEM -/

variable {O D R : Type}

/-- The shared key has `keyBits` bits, any number from 256 to 384. -/
class KeyLength where more : Fin 129

notation "keyBits" => 256 + Fin.val KeyLength.more
variable [KeyLength]

/-- A shared key. -/
abbrev SharedKey : Type := Fin keyBits → Bit

/-- The input of the final hash: the pre-key or the rejection secret, the salt, and a digest of 56
bytes. The digest is spread over the free fields, which hold all of it if `lm ≥ 136`. -/
def finalInput (k : Bytes40) (salt : Fin 256 → Bit) (dg : Fin 448 → Bit) : HashInput lm → Bit :=
  hashInput 20 (toNumber (fun i => bitAt dg (lm + 256 + i)) 56) k (fun i => bitAt dg (lm + i))
    (Sum.elim salt fun i => bitAt dg i)

variable (P : Encryption lm)

/-- The two long hashes. The theorems allow any functions here. -/
structure Encryption.Digest where
  /-- The hash of the seed and the public key. -/
  pkh : (Fin 320 ⊕ P.Pk → Bit) → Fin 512 → Bit
  /-- The hash of `pkh` and the ciphertext. It may also read the public key. -/
  rest : (Fin 512 ⊕ Fin 320 ⊕ P.Pk ⊕ P.Ciphertext → Bit) → Fin 448 → Bit

/-- The digest of a public key and a ciphertext. -/
def Encryption.Digest.run {P : Encryption lm} (dig : P.Digest)
    (x : Fin 320 ⊕ P.Pk ⊕ P.Ciphertext → Bit) : Fin 448 → Bit :=
  dig.rest (Sum.elim (dig.pkh (Sum.elim (x ∘ inl) ((x ∘ inr) ∘ inl))) x)

instance : CoeFun P.Digest fun _ => (Fin 320 ⊕ P.Pk ⊕ P.Ciphertext → Bit) → Fin 448 → Bit :=
  ⟨Encryption.Digest.run⟩

/-- The positions of a ciphertext to which the bits of `pkh` are added. -/
class Encryption.RelabelPositions where
  bitOf : P.Ct → Option (Fin 512)
  inj : ∀ i j n, bitOf i = some n → bitOf j = some n → i = j

/-- They are the last 64 bytes of the long tag. -/
instance : P.withLongTag.RelabelPositions :=
  ⟨Sum.elim (fun i => if h : 576 ≤ i.1 then some ⟨i - 576, by omega⟩ else none) fun _ => none, by
  rintro (i | i) (j | j) n a b <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b <;> try contradiction
  split at a <;> split at b <;> try contradiction
  have e := Fin.mk.inj ((Option.some.inj a).trans (Option.some.inj b).symm)
  exact congrArg inl (Fin.ext (by omega))⟩

/-- Add the string `n` to these positions. -/
def Encryption.flip [P.RelabelPositions] (n : Fin 512 → Bit) (c : P.Ciphertext → Bit) :
    P.Ciphertext → Bit :=
  Sum.elim (c ∘ inl) fun i => (RelabelPositions.bitOf i).elim (c (inr i)) (c (inr i) + n ·)

/-- The paper's Relabel, which is its own inverse. -/
def Encryption.Digest.relabel {P : Encryption lm} [P.RelabelPositions] (dig : P.Digest)
    (seed : Bytes40) (pk : P.Pk → Bit) : (P.Ciphertext → Bit) → P.Ciphertext → Bit :=
  P.flip (dig.pkh (Sum.elim seed pk))

variable (dig : P.Digest) (H : Hash lm)

/-- The shared key: the hash of the pre-key `k`, the salt and the digest. -/
def Encryption.sharedKey (seed : Bytes40) (pk : P.Pk → Bit) (k : Bytes40)
    (ct : P.Ciphertext → Bit) : SharedKey :=
  fun i => H (finalInput k ((ct ∘ inl) ∘ inl) (dig (Sum.elim seed (Sum.elim pk ct)))) ⟨i, by omega⟩

/-- The paper's Decaps, after Relabel. An invalid ciphertext is answered with the rejection secret
`z` in place of the pre-key. So is one that a game has barred. -/
def Encryption.decaps (seed : Bytes40) (sk : P.Sk) (z : Bytes40) (barred : Prop)
    (ct : P.Ciphertext → Bit) : SharedKey :=
  P.sharedKey dig H seed (P.publicKey (P.matrix H seed) sk)
    (if ¬ barred ∧ P.decryptAndCheck H seed sk ct none = 1
    then P.decryptAndCheck H seed sk ct ∘ some else z) ct

/-! ## The cost of encryption

A decapsulation query is charged the size of circuits that encrypt and compute the digest. -/

/-- A program without memory accesses. -/
def IsCircuit : {ι : Type} → Program D R O ι → Prop
  | _, .out _ => True
  | _, .gate _ _ _ M => IsCircuit M
  | _, .hash _ M => IsCircuit M
  | _, _ => False

/-- Some circuit of cost `c` encrypts, where a hash query costs `h`. -/
def Encryption.EncryptionCost (h c : ℕ) : Prop :=
  ∃ M : Program (HashInput lm) (Fin 1088) P.Ciphertext (Fin 320 ⊕ P.Pk ⊕ SaltAndMessage lm),
    IsCircuit M ∧ M.cost h ≤ c ∧
  ∀ H seed pk w m, M.run H (Sum.elim seed (Sum.elim pk w)) m =
    P.encryptWith H seed pk (P.coins H seed w) w

/-- Circuits compute `pkh` and the digest. The cost `e` counts their gates, and 512 more for
Relabel. -/
def Encryption.DigestCost (e : ℕ) : Prop :=
  ∃ (M : Program Empty Empty (Fin 512) (Fin 320 ⊕ P.Pk))
    (N : Program Empty Empty (Fin 448) (Fin 512 ⊕ Fin 320 ⊕ P.Pk ⊕ P.Ciphertext)),
  (IsCircuit M ∧ IsCircuit N) ∧ M.cost 1 + N.cost 1 + 512 ≤ e ∧ ∀ m,
    (∀ x, M.run id x m = dig.pkh x) ∧ ∀ x, N.run id x m = dig.rest x

end ShannonKEM.Transform
