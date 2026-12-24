import Standards.BinaryField
import Standards.Rfc5869

/-!
# RFC 8645, Re-keying Mechanisms for Symmetric Keys (August 2019), second text

A string of `s` bits is a number below `2^s`, read as the binary fraction `0.a_s … a_1`. Its blocks are the digits
of that fraction in base `2^n`, and what lies beyond its end is zero. Blocks, sections, frames and messages are
counted from 0, so that index `i` is the text's `i + 1`. Each result is given in closed form where there is one.
-/
namespace Standards.Rfc8645Second

/-! ## 3 Basic terms and definitions -/

/-- 3: `V_s`. `Int_s` is `toFin`, `Vec_s` is `ofFin`, `|` is `++` and `(xor)` is `^^^`. -/
abbrev V (s : Nat) := BitVec s

variable {s m n : Nat}

/-- 3: block `j` of `X`, filled with zeros where `X` has ended. -/
def piece (n : Nat) (X : V s) (j : Nat) : V n := .ofNat n (X.toNat * 2 ^ (n * (j + 1)) / 2 ^ s)

/-- 3: the first `s` bits of `G 0 | G 1 | …`. -/
def join (s : Nat) [NeZero n] (G : Nat → V n) : V s :=
  .ofNat s ((List.range (ceilDiv s n)).map fun j => (G j).toNat * 2 ^ s / 2 ^ (n * (j + 1))).sum

/-- 3. -/
def MSB (i : Nat) (X : V s) (_h : i ≤ s := by bound) : V i := piece i X 0

def LSB (i : Nat) (X : V s) (_h : i ≤ s := by bound) : V i := .ofNat i X.toNat

/-- 3: `Inc_c` applied `j` times. -/
def advance (c : Nat) (X : V s) (j : Nat) : V s := .ofNat s (2 ^ c * (X.toNat / 2 ^ c) + (X.toNat + j) % 2 ^ c)

def Inc (c : Nat) (X : V s) (_h : c ≤ s := by bound) : V s := advance c X 1

/-- 3, 6.3.4: a block cipher. -/
structure Cipher where
  k : Nat
  n : Nat
  E : V k → V n → V n
  D : V k → V n → V n
  octets : 8 ∣ k ∧ 8 ∣ n ∧ 0 < n

instance (B : Cipher) : NeZero B.n := ⟨by have := B.octets; omega⟩

def Cipher.Permutes (B : Cipher) : Prop := ∀ K X, B.D K (B.E K X) = X ∧ B.E K (B.D K X) = X

/-- 3: why a mechanism gives no result. -/
inductive Refusal
  | parameters | tooLong | incomplete | FAIL
  deriving DecidableEq

def require (p : Prop) [Decidable p] (otherwise : Refusal) : Except Refusal Unit :=
  if p then .ok () else .error otherwise

/-! ## 5 External re-keying -/

/-- 5.1: `q` messages of these lengths fit into `L`, and one more does not. -/
def Explicit (L : Nat) (length : Nat → Nat) (q : Nat) : Prop :=
  ((List.range q).map length).sum ≤ L ∧ L < ((List.range (q + 1)).map length).sum

/-- 5.1: the same, if every message has the maximum length. -/
def Implicit (L m_max q : Nat) : Prop := Explicit L (fun _ => m_max) q

/-- 5.2.1, 5.3.1: `E_K(Vec_n(j))`. -/
def Cipher.output (B : Cipher) (K : V B.k) (j : Nat) : V B.n := B.E K (.ofNat _ j)

/-- 5.2.1: the frame keys are the pieces of `k` bits. -/
def ExtParallelC (B : Cipher) (K : V B.k) (t : Nat) : Except Refusal (V (t * B.k)) := do
  require (t * B.k ≤ 2 ^ B.n * B.n) .tooLong
  return join _ (B.output K)

/-- 5.2.2: HKDF-Expand with keys of `κ` octets. -/
structure Expansion where
  H : Hash
  κ : Nat
  sizes : H.L ≤ κ ∧ κ ≤ 255 * H.L ∧ κ < H.max

abbrev Expansion.Key (F : Expansion) := Vector Byte F.κ

abbrev Expansion.Label (F : Expansion) := {label : Bytes // F.H.B + F.H.L + label.length + 1 < F.H.max}

/-- 5.2.2. -/
def ExtParallelH (F : Expansion) (label : F.Label) (K : F.Key) (t : Nat) : Except Refusal (Vector Byte (t * F.κ)) :=
  have := F.sizes
  if h : t * F.κ ≤ 255 * F.H.L then .ok (Rfc5869.HKDF_Expand F.H K label _ ⟨by bound, h⟩ ⟨by bound, label.2⟩)
  else .error .tooLong

/-- 5.2.3: a level of the tree, in which each key of the level above has `W` children. -/
structure Level (Key : Type) where
  W : Nat
  KDF : Key → Nat → Key

variable {Key : Type}

/-- 5.2.3: the number of keys below one key. -/
def width (levels : List (Level Key)) : Nat := (levels.map (·.W)).prod

/-- 5.2.3: key `w` of a level comes from its parent. The levels are listed upwards from that one to level 1. -/
def node (K : Key) : List (Level Key) → Nat → Key
  | [], _ => K
  | level :: above, w => level.KDF (node K above (w / level.W)) (w + 1)

/-- 5.2.3: the levels are listed from 1 to `h`. -/
def ExtKeyTree (levels : List (Level Key)) (K : Key) (i : Fin (width levels)) : Key := node K levels.reverse i

/-- 5.2.3: frame `i` is the first under its ancestor in the level that has these levels below it. -/
def Renews (below : List (Level Key)) (i : Nat) : Prop := width below ∣ i

/-- 5.2.3: the example. -/
def threeLevels (KDF : Key → String → Nat → Key) (W : Nat) : List (Level Key) :=
  ["level1", "level2", "level3"].map fun label => ⟨W, (KDF · label)⟩

/-- 5.3: a serial construction, in which the state after `i` updates gives frame key `i`. -/
def serial (update frame : Key → Key) (K : Key) (i : Nat) : Key := frame (Nat.repeat update i K)

/-- 5.3.1. -/
def ExtSerialC (B : Cipher) (K : V B.k) (i : Nat) : Except Refusal (V B.k) := do
  let J := ceilDiv B.k B.n
  require (2 * J ≤ 2 ^ B.n) .parameters
  return serial (fun K => join _ fun j => B.output K (J + j)) (fun K => join _ (B.output K)) K i

/-- 5.3.2, 5.4: `HKDF-Expand(K, label, k)`. In 5.4 the label is the additional entropy. -/
def Expansion.derive (F : Expansion) (label : F.Label) (K : F.Key) : F.Key :=
  have := F.sizes
  Rfc5869.HKDF_Expand F.H K label _ (by bound) ⟨by bound, label.2⟩

/-- 5.3.2. -/
def ExtSerialH (F : Expansion) (label1 label2 : F.Label) (K : F.Key) (i : Nat) : Except Refusal F.Key := do
  require (label1 ≠ label2) .parameters
  return serial (F.derive label2) (F.derive label1) K i

/-! ## 6 Internal re-keying -/

/-- 6.1: only the first section of each message counts. The implicit approach is `Implicit L N`. -/
def ExplicitInternal (L N : Nat) (length : Nat → Nat) (q : Nat) : Prop := Explicit L (fun i => min (length i) N) q

/-- 6.2.1: the size of a section, in bits. -/
abbrev Size (n : Nat) := {N : Nat // 0 < N ∧ n ∣ N}

instance (N : Size n) : NeZero N.val := ⟨by have := N.2; omega⟩

/-- 6.2.1: the section in which block `j` begins. -/
def Size.sectionOf (N : Size n) (j : Nat) : Nat := j * n / N.val

/-- 6.2.1. -/
def D : V 1024 := join _ fun i => BitVec.ofNat 8 (0x80 + i)

variable (B : Cipher)

/-- 6.2.1. -/
def ACPKM (K : V B.k) : V B.k := join _ fun j => B.E K (piece B.n D j)

/-- 6.2.1: the section keys. -/
def chain (K : V B.k) (i : Nat) : V B.k := Nat.repeat (ACPKM B) i K

/-- 6.2.2, 6.2.3, 6.3.2, 6.3.3: counter mode from the block `first`, with a key for each section. With
`chain B K` for `key` it is the GCTR of 6.2.3. -/
def counterMode (N : Size B.n) (key : Nat → V B.k) (c : Nat) (first : V B.n) (X : V m) : V m :=
  X ^^^ join m fun j => B.E (key (N.sectionOf j)) (advance c first j)

/-- 6.2.2, 6.2.3 and 6.3.2 to 6.3.6. -/
abbrev KeySize : Prop := 128 ≤ B.k ∧ B.k ≤ 512

/-- 6.2.2, 6.3.2, 6.3.4, 6.3.5. -/
abbrev Sizes : Prop := KeySize B ∧ 64 ≤ B.n ∧ B.n ≤ 512

/-- 6.2.2, 6.3.2. -/
abbrev ForCTR (c : Nat) : Prop := Sizes B ∧ 32 ≤ c ∧ 4 * c ≤ 3 * B.n ∧ 8 ∣ c

/-- 6.2.2: encryption, and decryption. -/
def CTR_ACPKM (c : Nat) (N : Size B.n) (K : V B.k) (ICN : V (B.n - c)) (X : V m) : Except Refusal (V m) := do
  require (ForCTR B c) .parameters
  require (2 * m ≤ B.n * 2 ^ c) .tooLong
  return counterMode B N (chain B K) c (piece _ ICN 0) X

/-- 6.2.3, 6.3.3: `f` without its leading term. Bit `i` is the coefficient of `a^i`. -/
def f (n : Nat) : V n := .ofNat n (if n = 128 then 2 ^ 7 + 2 ^ 2 + 2 ^ 1 + 1 else 2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1)

/-- 6.2.3: a block as an element of the field. Its first bit is the coefficient of `a^0`. -/
def element (X : V n) : GF2 n (f n) := X.reverse

def ofElement (x : GF2 n (f n)) : V n := BitVec.reverse x

/-- 6.2.3, 6.3.3: `X_1 H^m + X_2 H^(m - 1) + … + X_m H`. -/
def GHASH (X : V s) (H : V n) (_h : n ∣ s) : V n :=
  ofElement ((List.finRange (s / n)).map fun i : Fin _ => element (piece n X i) * element H ^ (i.rev.val + 1)).sum

/-- 6.2.3, 6.3.3. -/
abbrev ForGCM (c t : Nat) : Prop :=
  KeySize B ∧ (B.n = 128 ∨ B.n = 256) ∧ B.n ≤ 4 * c ∧ 2 * c ≤ B.n ∧ 8 ∣ c ∧ t ≤ B.n

/-- 6.2.3, 6.3.3: counter block `j` under a nonce. `ICB_0` is block 1. -/
def counter (c : Nat) (ICN : V (n - c)) (j : Nat) : V n := advance c (piece n ICN 0) j

/-- 6.2.3, 6.3.3: `X` with the fewest zeros that complete a block. -/
def completed (n : Nat) [NeZero n] (X : V s) : V (n * ceilDiv s n) := piece _ X 0

/-- 6.2.3, 6.3.3: the authentication tag, under the key `K` of the first section. -/
def tag (c t : Nat) (K : V B.k) (ICN : V (B.n - c)) {a : Nat} (A : V a) (C : V m) : V t :=
  let lengths : V B.n := .ofNat _ (a * 2 ^ (B.n / 2) + m)
  let S := GHASH (completed B.n A ++ completed B.n C ++ lengths) (B.E K 0)
    (Nat.dvd_add (Nat.dvd_add (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)) (Nat.dvd_refl _))
  piece t (B.E K (counter c ICN 1) ^^^ S) 0

/-- 6.2.3, 6.3.3: the lengths fit into half a block each. -/
abbrev Countable (a m : Nat) : Prop := a < 2 ^ (B.n / 2) ∧ m < 2 ^ (B.n / 2)

variable (c t : Nat) (N T : Size B.n) (K : V B.k) {a : Nat}

/-- 6.2.3: what encryption and decryption share. -/
def GCM_ACPKM.crypt (ICN : V (B.n - c)) (a : Nat) (X : V m) : Except Refusal (V m) := do
  require (ForGCM B c t) .parameters
  require (2 * (m + 2 * B.n) ≤ B.n * 2 ^ c ∧ Countable B a m) .tooLong
  return counterMode B N (chain B K) c (counter c ICN 2) X

/-- 6.2.3. -/
def GCM_ACPKM.encrypt (ICN : V (B.n - c)) (P : V m) (A : V a) : Except Refusal (V (m + t)) := do
  let C ← crypt B c t N K ICN a P
  return C ++ tag B c t K ICN A C

def GCM_ACPKM.decrypt (ICN : V (B.n - c)) (A : V a) (C : V m) (T : V t) : Except Refusal (V m) := do
  let P ← crypt B c t N K ICN a C
  require (T = tag B c t K ICN A C) .FAIL
  return P

/-- 6.3.1. `T` is `T*`. -/
def ACPKM_Master (d l : Nat) : Except Refusal (V (d * l)) := do
  require (d ∣ T.val) .parameters
  CTR_ACPKM B (B.n / 2) T K (.allOnes _) 0

/-- 6.3.1: the key material `K[j]` for the sections of a message of `m` bits. -/
def material (d m : Nat) : Except Refusal (Nat → V d) := piece d <$> ACPKM_Master B T K d (ceilDiv m N)

/-- 6.3.2: encryption, and decryption. -/
def CTR_Master (ICN : V (B.n - c)) (X : V m) : Except Refusal (V m) := do
  require (ForCTR B c) .parameters
  require (m ≤ B.n * 2 ^ c) .tooLong
  return counterMode B N (← material B N T K B.k m) c (piece _ ICN 0) X

/-- 6.3.3. -/
def GCM_Master.GCTR (ICB : V B.n) (X : V m) : Except Refusal (V m) := do
  return counterMode B N (← material B N T K B.k m) c ICB X

/-- 6.3.3: what encryption and decryption share, with the key of the first section. -/
def GCM_Master.crypt (ICN : V (B.n - c)) (a : Nat) (X : V m) : Except Refusal (V B.k × V m) := do
  require (ForGCM B c t) .parameters
  require (m + 2 * B.n ≤ B.n * 2 ^ c ∧ Countable B a m) .tooLong
  return (piece _ (← ACPKM_Master B T K B.k 1) 0, ← GCTR B c N T K (counter c ICN 2) X)

/-- 6.3.3. -/
def GCM_Master.encrypt (ICN : V (B.n - c)) (P : V m) (A : V a) : Except Refusal (V (m + t)) := do
  let (K₁, C) ← crypt B c t N T K ICN a P
  return C ++ tag B c t K₁ ICN A C

def GCM_Master.decrypt (ICN : V (B.n - c)) (A : V a) (C : V m) (T' : V t) : Except Refusal (V m) := do
  let (K₁, P) ← crypt B c t N T K ICN a C
  require (T' = tag B c t K₁ ICN A C) .FAIL
  return P

/-- 6.3.4 to 6.3.6: the sequence `C_0, C_1, …`, in which each block is computed from the one before. -/
def feedback (C₀ : V n) (step : Nat → V n → V n) : Nat → V n
  | 0 => C₀
  | j + 1 => step j (feedback C₀ step j)

/-- 6.3.4 to 6.3.6: the key material for each block of a message that has at least one. -/
def blockKeys (d m : Nat) : Except Refusal (Nat → V d) := do
  require (0 < m) .incomplete
  return (← material B N T K d m) ∘ N.sectionOf

/-- 6.3.4. -/
def CBC_Master.encrypt (IV : V B.n) (P : V m) : Except Refusal (V m) := do
  require (B.n ∣ m) .incomplete
  let key ← blockKeys B N T K B.k m
  return join m fun j => feedback IV (fun j C => B.E (key j) (piece _ P j ^^^ C)) (j + 1)

def CBC_Master.decrypt (IV : V B.n) (C : V m) : Except Refusal (V m) := do
  require (B.n ∣ m) .incomplete
  let key ← blockKeys B N T K B.k m
  return join m fun j => B.D (key j) (piece _ C j) ^^^ piece _ (IV ++ C) j

/-- 6.3.5. -/
def CFB_Master.encrypt (IV : V B.n) (P : V m) : Except Refusal (V m) := do
  let key ← blockKeys B N T K B.k m
  return join m fun j => feedback IV (fun j C => B.E (key j) C ^^^ piece _ P j) (j + 1)

def CFB_Master.decrypt (IV : V B.n) (C : V m) : Except Refusal (V m) := do
  let key ← blockKeys B N T K B.k m
  return C ^^^ join m fun j => B.E (key j) (piece _ (IV ++ C) j)

/-- 6.3.6. -/
def R (n : Nat) : V n := .ofNat n (if n = 64 then 0b11011 else if n = 128 then 0b10000111 else 0b10000100101)

/-- 6.3.6: for `r < n`, the product with `a` modulo `a^n + R_n`, where the last bit is the coefficient of `a^0`. -/
def Generate_Subkey (K1 : V n) (r : Nat) (_h : r ≤ n := by bound) : V n :=
  if r = n then K1 else HMul.hMul (α := GF2 n (R n)) (β := GF2 n (R n)) K1 (2#n)

/-- 6.3.6: the length of the last block. -/
def lastLength (m n : Nat) [NeZero n] : Fin (n + 1) :=
  if n ∣ m then .last n else ⟨m % n, Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero n))⟩

/-- 6.3.6: a bit 1 follows the message, which lies in no block if the last block is complete. -/
def OMAC_Master (M : V m) : Except Refusal (V B.n) := do
  require (B.n = 64 ∨ B.n = 128 ∨ B.n = 256) .parameters
  let key ← blockKeys B N T K (B.k + B.n) m
  let b := ceilDiv m B.n
  let SK (j : Nat) := if j + 1 = b then Generate_Subkey (LSB B.n (key j)) (lastLength m B.n) else 0
  return feedback 0 (fun j C => B.E (MSB B.k (key j)) (piece _ (M ++ 1#1) j ^^^ C ^^^ SK j)) b

/-! ## 7 Joint usage -/

/-- 7: the encryption of message `i`, with frames of `q` messages and the lifetime `L`. -/
def joint (F : Expansion) (label1 label2 : F.Label) (L q : Nat) (K : F.Key) (i : Nat) (ICN : V (B.n - c)) (P : V m)
    (A : V a) : Except Refusal (V (m + t)) := do
  require (8 * F.κ = B.k ∧ 0 < q ∧ q * N.val ≤ L) .parameters
  let frame ← ExtSerialH F label1 label2 K (i / q)
  GCM_ACPKM.encrypt B c t N (.ofNat _ (natOfBytesBE frame)) ICN P A

end Standards.Rfc8645Second
