import ConstantNoise.Definitions.Compression

/-!
# The scheme

Gen, Enc, Encaps and Decaps, with the exact inputs of the hash functions. A tuple stands for the concatenation of its
parts.
-/

noncomputable section
namespace ConstantNoise
open Parameters

/-! ## The hash functions -/

inductive Shake | shake128 | shake256
  deriving DecidableEq

/-- The number of bits in a hash block. -/
def Shake.blockLength : Shake → ℕ
  | shake128 => 1344
  | shake256 => 1088

/-- Each of the two functions maps a string to a sequence of bits. -/
abbrev Hash : Type := Shake → List F2 → Tape

/-- Hash the value `a`, and take as many bits of the output as a value of `β` has. -/
def Hash.shake128 {α β : Type} [Format α] [Format β] (H : Hash) (a : α) : β := ofBits (H .shake128 (toBits a))

@[inherit_doc Hash.shake128]
def Hash.shake256 {α β : Type} [Format α] [Format β] (H : Hash) (a : α) : β := ofBits (H .shake256 (toBits a))

variable (H : Hash)

@[irreducible] def chainLength (i : Fin 9) : ℕ := if i = 8 then 128 else 2 ^ 21

/-- The block B_j of chain `i` of `ξ`. Its first 256 bits are the link that enters the next step. -/
def chainBlock (ξ : Str 704) (i : Fin 9) : (j : ℕ) → Str 1088
  | 0 => 0
  | j + 1 => H.shake256 (ξ, word (2 ^ 32 * i + (j + 1)), (reread (chainBlock ξ i j) : Str 256))

def chainEnd (ξ : Str 704) (i : Fin 9) : Str 1088 := chainBlock H ξ i (chainLength i)

def tag (ξ : Str 704) : Str 384 := reread (chainEnd H ξ 8)

def slow (ξ : Str 704) : Str 1088 := ∑ i : Fin 8, chainEnd H ξ i.castSucc

/-! ## Keys -/

abbrev SecretKey : Type := Str 512
/-- (label, seed_A, Σ) -/
abbrev PublicKey : Type := Str 64 × Str 256 × (Fin L → Str k)
abbrev SecretSets : Type := Fin L → Finset (Fin n)
/-- The matrix M, which is A on top of Σ. -/
abbrev KeyMatrix : Type := Fin (n + L) → Str k

/-- The eight ASCII characters of the label. -/
def label : Str 64 := word 0x4e504c74736e6f63

/-- (seed_x, seed_A) -/
def seeds (sk : SecretKey) : Str 512 × Str 256 :=
  H.shake256 (sk, label, word k, word n, word w, word P, word 128, word 7718684)

def matrixA (seedA : Str 256) : Fin n → Str k := fun i => H.shake256 (seedA, word 0, word i)

open Classical in
/-- Read four-byte integers, discard those that are at least 3130 n, and take the first `w` distinct residues. -/
def readSet (s : Tape) : Finset (Fin n) :=
  let integer (i : ℕ) := num ((s.drop (32 * i)).take 32)
  let residues (count : ℕ) := Finset.univ.filter fun r : Fin n => ∃ i < count, integer i < 3130 * n ∧ integer i % n = r
  Finset.univ.filter fun r => ∃ count, r ∈ residues count ∧ (residues count).card ≤ w

def secretSets (sk : SecretKey) : SecretSets := fun j => readSet (H .shake256 (toBits ((seeds H sk).1, word 10, word j)))

/-- **Gen** draws a uniform secret key, and publishes this. -/
def publicKey (sk : SecretKey) : PublicKey :=
  let seedA := (seeds H sk).2
  (label, seedA, fun j => syndrome (secretSets H sk j) (matrixA H seedA))

def matrixM (pk : PublicKey) : KeyMatrix := Fin.append (matrixA H pk.2.1) pk.2.2

/-- The hash h of a public key. -/
def keyHash (pk : PublicKey) : Str 256 := H.shake256 pk

/-! ## Enc and Encaps -/

abbrev Salt : Type := Str 256
abbrev SharedKey : Type := Str 256
/-- (salt, τ, r₀, r₁, y) -/
abbrev Ciphertext : Type := Salt × Str 384 × Str 384 × Str 192 × Compressed
/-- The columns of S. -/
abbrev Secrets : Type := Fin 64 → Str k

/-- ξ = h ‖ salt ‖ m, with four bytes for each symbol. -/
def messageInput (h : Str 256) (salt : Salt) (m : Message) : Str 704 :=
  reread (h, salt, fun g => (reread (symbols m g) : Str 32))

/-- Each hash block gives 42 integers of four bytes. -/
def innerCode (r₀ : Str 384) : InnerCode := fun j r =>
  let index : ℕ := 64 * j.modNat + r
  let integers : Fin 42 → Str 32 := H.shake128 (r₀, word (2 ^ 32 * j.divNat + index / 42))
  reread (integers (Fin.ofNat 42 index))

def publicString (σ : Str 256) : PublicString :=
  (fun i => H.shake128 (σ, word 8, word i), fun i => H.shake128 (σ, word 2, word i))

def senderSecrets (σ rnd : Str 256) : Secrets := fun r => H.shake256 (σ, rnd, word 3, word r)

def senderCoins (σ rnd : Str 256) : Coins := fun i => H.shake256 (σ, rnd, word 5, word i)

/-- The product M S. -/
def parities (M : KeyMatrix) (S : Secrets) : Body := fun i r => M i ⬝ᵥ S r

/-- **Enc.** There is no output if the compression aborts. -/
def encrypt (pk : PublicKey) (salt : Salt) (m : Message) : Option (Ciphertext × SharedKey) :=
  let ξ := messageInput (keyHash H pk) salt m
  let (r₀, K, rnd, r₁) : Str 384 × SharedKey × Str 256 × Str 192 := reread (slow H ξ)
  let σ : Str 256 := reread r₀
  let Z := parities (matrixM H pk) (senderSecrets H σ rnd) + codeword (innerCode H r₀) m
  (compress (publicString H σ) (senderCoins H σ rnd) Z).map fun y => ((salt, tag H ξ, r₀, r₁, y), K)

/-- The message that five four-byte integers determine. -/
def messageOf (c : Fin 5 → Str 20 × Str 10 × Str 2) : Message :=
  (fun g => (c g).1, fun g => (c (g.castAdd 2)).2.1)

/-- **Encaps**, with the fresh random bits `z`. -/
def encaps (pk : PublicKey) (z : Str 512) : Option (Ciphertext × SharedKey) :=
  let (salt, c) : Salt × (Fin 5 → Str 20 × Str 10 × Str 2) := H.shake256 (keyHash H pk, z, word 0)
  encrypt H pk salt (messageOf c)

/-! ## Decaps -/

/-- Add to row n + j of `Y` the rows that are indexed by x_j. This cancels the sender's secrets. -/
def addSecretRows (x : SecretSets) (Y : Body) : Fin L → Str 64 := fun j => back Y j + syndrome (x j) (front Y)

/-- The candidates that have the tag τ. -/
def matching (sk : SecretKey) (ct : Ciphertext) : Set Message :=
  let (salt, τ, r₀, _, y) := ct
  let Y := expand (publicString H (reread r₀)) y
  {m | m ∈ decode (innerCode H r₀) (addSecretRows (secretSets H sk) Y) ∧
    tag H (messageInput (keyHash H (publicKey H sk)) salt m) = τ}

open Classical in
/-- Encrypt `m` again, and return its key if this gives the ciphertext `ct`. The result `none` is a rejection. -/
def reencrypt (sk : SecretKey) (ct : Ciphertext) (m : Message) : Option SharedKey :=
  (encrypt H (publicKey H sk) ct.1 m).bind fun (ct', K) => if ct' = ct then some K else none

/-- **Decaps** encrypts a candidate with the right tag again. The specification leaves one choice open: if there are
several such candidates, it may use any of them or reject. The theorems hold for every way of choosing. -/
def IsDecaps (decaps : Hash → SecretKey → Ciphertext → Option SharedKey) : Prop :=
  ∀ H sk ct, (∃ m ∈ matching H sk ct, decaps H sk ct = reencrypt H sk ct m) ∨
    (decaps H sk ct = none ∧ ¬ ∃! m, m ∈ matching H sk ct)

end ConstantNoise
