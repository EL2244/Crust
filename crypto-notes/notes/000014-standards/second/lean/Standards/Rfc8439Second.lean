import Standards.Rfc5116

/-!
# RFC 8439, ChaCha20 and Poly1305 for IETF Protocols (June 2018), second text

This text follows the prose, the figures and the examples, which 2.3.1 makes normative. A little-endian string is
the number whose digits in base 256 are its octets, and each result is given in closed form where there is one.
-/
namespace Standards.Rfc8439Second

/-! ## 1.1 Conventions -/

/-- 1.1: digit `i` of `x` in base `β`, counted from the least significant. -/
def digit (β : Nat) [NeZero β] (x i : Nat) : Fin β := (x / β ^ i : Nat) mod β

/-- 1.1: the number with the digits `d`. -/
def number {β n : Nat} (d : Vector (Fin β) n) : Nat := ((List.finRange n).map fun i => d[i].val * β ^ i.val).sum

/-- 1.1: the `n` least significant octets of `x`, in little-endian order. -/
def octets (n x : Nat) : Vector Byte n := .ofFn fun i => .ofFin (digit (2 ^ 8) x i)

/-- 1.1: the elements of the state, with addition modulo `2^32`. -/
abbrev Word := Fin (2 ^ 32)

abbrev State := Vector Word 16

/-- 1.1: the vector as a matrix. -/
def cell (row column : Fin 4) : Fin 16 := ⟨4 * row.val + column.val, by omega⟩

def row (i : Fin 16) : Fin 4 := ⟨i.val / 4, by omega⟩

def column (i : Fin 16) : Fin 4 := ⟨i.val % 4, by omega⟩

/-! ## 2.1 to 2.4 ChaCha20 -/

/-- 2.1: `^`. -/
def xor (x y : Word) : Word := ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

/-- 2.1: `<<< n`. What a multiplication by `2^n` carries out of the word comes back in at the low end. -/
def roll (n : Fin 32) (x : Word) : Word :=
  (digit (2 ^ 32) (2 ^ n.val * x.val) 0) + (digit (2 ^ 32) (2 ^ n.val * x.val) 1)

/-- 2.1: one line of the quarter round, after which `a, b` and `c, d` change places. -/
def line (v : Vector Word 4) (n : Fin 32) : Vector Word 4 :=
  #v[v[2], roll n (xor v[3] (v[0] + v[1])), v[0] + v[1], v[1]]

/-- 2.1: the quarter round on `a, b, c, d`. -/
def quarter (v : Vector Word 4) : Vector Word 4 := [16, 12, 8, 7].foldl line v

/-- 2.2: `QUARTERROUND(x, y, z, w)`, for four different indices. -/
def QUARTERROUND (xyzw : Vector (Fin 16) 4) (s : State) (_h : xyzw.toList.Nodup := by decide) : State :=
  .ofFn fun i => match xyzw.finIdxOf? i with
    | some r => (quarter (xyzw.map (s[·])))[r]
    | none => s[i]

/-- 2.3: four quarter rounds on the parallel lines of the matrix that move `slope` columns to the right in each
row, modulo 4. Slope 0 gives the column round and slope 1 the diagonal round. -/
def round (slope : Fin 4) (s : State) : State :=
  let q : Vector (Vector Word 4) 4 := .ofFn fun j => quarter (.ofFn fun r => s[cell r (j + slope * r)])
  .ofFn fun i => q[column i - slope * row i][row i]

/-- 2.3: the 20 rounds. -/
def rounds (s : State) : State := (List.finRange 20).foldl (fun s i => round ⟨i.val % 2, by omega⟩ s) s

abbrev Key := Vector Byte 32

abbrev Nonce := Vector Byte 12

/-- 2.3: words 0 to 3. -/
def constants : Vector Word 4 := #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]

/-- 2.3: the initial state, as the digits of one number of 512 bits. -/
def initial (key : Key) (counter : Word) (nonce : Nonce) : State :=
  .ofFn fun i => digit (2 ^ 32) (number constants + (2 ^ 32) ^ 4 * natOfBytesLE key + (2 ^ 32) ^ 12 * counter.val +
    (2 ^ 32) ^ 13 * natOfBytesLE nonce) i

/-- 2.3: the state at the end of the block function. -/
def final (s : State) : State :=
  let t := rounds s
  .ofFn fun i => t[i] + s[i]

/-- 2.3: the block function. -/
def block (key : Key) (counter : Word) (nonce : Nonce) : Vector Byte 64 :=
  octets 64 (number (final (initial key counter nonce)))

/-- 2.4: octet `p` of the `2^32` blocks of keystream under a key and a nonce. -/
def keystream (key : Key) (nonce : Nonce) (p : Fin (64 * 2 ^ 32)) : Byte :=
  (block key ⟨p.val / 64, by omega⟩ nonce)[p.val % 64]

/-- 2.4: encryption, and decryption. -/
def chacha20 (key : Key) (counter : Word) (nonce : Nonce) {n : Nat} (text : Vector Byte n)
    (h : 64 * counter.val + n ≤ 64 * 2 ^ 32 := by bound) : Vector Byte n :=
  .ofFn fun i => text[i] ^^^ keystream key nonce ⟨64 * counter.val + i.val, by omega⟩

/-! ## 2.5, 2.6 Poly1305 -/

/-- 2.5: what octet `i` of `r` is required to be. -/
def Clamped (r : Vector (Fin 256) 16) : Prop :=
  (∀ i ∈ ([3, 7, 11, 15] : List (Fin 16)), r[i].val < 16) ∧ ∀ i ∈ ([4, 8, 12] : List (Fin 16)), 4 ∣ r[i].val

/-- 2.5: the octets of `r` with these bits cleared. -/
def clamp (r : Vector (Fin 256) 16) : Vector (Fin 256) 16 :=
  .ofFn fun i =>
    if i ∈ [3, 7, 11, 15] then ⟨r[i].val % 16, by omega⟩
    else if i ∈ [4, 8, 12] then ⟨4 * (r[i].val / 4), by omega⟩
    else r[i]

/-- 2.5: a one-time key in its two parts. -/
structure OneTimeKey where
  r : Nat
  s : Nat

def OneTimeKey.ofOctets (key : Vector Byte 32) : OneTimeKey where
  r := number (clamp (.ofFn fun i => key[i].toFin))
  s := natOfBytesLE key / 2 ^ 128

/-- 2.5. -/
def P : Nat := 2 ^ 130 - 5

/-- 2.5: block `i` of the message as a number, with one bit beyond its octets. -/
def coefficient (message : Bytes) (i : Nat) : Nat :=
  (digit (2 ^ 128) (natOfBytesLE message) i).val + 256 ^ min 16 (message.length - 16 * i)

/-- 2.5: the accumulator after `q` blocks `c₀, c₁, …`, which is `c₀ r^q + c₁ r^(q - 1) + …` modulo `P`. -/
def accumulator (r : Nat) (message : Bytes) (q : Nat) : Nat :=
  ((List.finRange q).map fun i : Fin q => coefficient message i * r ^ (i.rev.val + 1)).sum % P

/-- 2.5: the tag. -/
def poly1305 (key : OneTimeKey) (message : Bytes) : Vector Byte 16 :=
  octets 16 (accumulator key.r message (ceilDiv message.length 16) + key.s)

/-- 2.6: a nonce of 64 bits, after the constant of the sender. -/
def widen (sender : Vector Byte 4) (nonce : Vector Byte 8) : Nonce := sender ++ nonce

/-- 2.6: the first 256 bits of the keystream. -/
def oneTimeKey (key : Key) (nonce : Nonce) : Vector Byte 32 := .ofFn fun i => keystream key nonce ⟨i.val, by omega⟩

/-! ## 2.8 The AEAD construction -/

/-- 2.8. -/
def P_MAX : Nat := 64 * (2 ^ 32 - 1)

def A_MAX : Nat := 2 ^ 64 - 1

/-- 2.8: the strings of at most `max` octets. -/
abbrev Text (max : Nat) := {X : Bytes // X.length ≤ max}

/-- 2.8: the inputs that encryption and decryption share. -/
structure Context where
  key : Key
  nonce : Nonce
  aad : Text A_MAX

/-- 2.8: why a received string gives no plaintext. -/
inductive Refusal
  | tooShort | tooLong | notAuthentic
  deriving DecidableEq

/-- 2.8: a string and its padding. -/
def padded (X : Bytes) : Bytes := X ++ List.replicate (-X.length mod 16).val 0

/-- 2.8: the message that Poly1305 is called with. -/
def authenticated (aad ciphertext : Bytes) : Bytes :=
  padded aad ++ padded ciphertext ++ octets 8 aad.length ++ octets 8 ciphertext.length

def Context.tag (c : Context) (ciphertext : Text P_MAX) : Vector Byte 16 :=
  poly1305 (.ofOctets (oneTimeKey c.key c.nonce)) (authenticated c.aad ciphertext)

/-- 2.8: ChaCha20 from block 1 on. -/
def Context.cipher (c : Context) (X : Text P_MAX) : Text P_MAX :=
  ⟨chacha20 c.key 1 c.nonce (first X.val.length X) (by have := X.2; simp [P_MAX] at *; omega), by simpa using X.2⟩

/-- 2.8: encryption. -/
def Context.seal (c : Context) (plaintext : Text P_MAX) : Bytes :=
  (c.cipher plaintext).val ++ c.tag (c.cipher plaintext)

/-- 2.8: decryption. -/
def Context.unseal (c : Context) (received : Bytes) : Except Refusal (Text P_MAX) :=
  if _ : received.length < 16 then .error .tooShort
  else if _ : P_MAX + 16 < received.length then .error .tooLong
  else
    let ciphertext : Text P_MAX := ⟨first (received.length - 16) received, by bound⟩
    if ciphertext.val ++ c.tag ciphertext = received then .ok (c.cipher ciphertext) else .error .notAuthentic

/-- 2.8, note 1: the block function of the original design, with a counter and a nonce of 64 bits. -/
def originalBlock (key : Key) (counter : Fin (2 ^ 64)) (nonce : Vector Byte 8) : Vector Byte 64 :=
  block key (digit (2 ^ 32) counter.val 0) (octets 4 (digit (2 ^ 32) counter.val 1).val ++ nonce)

/-- 2.8: distinct inputs of associated data, as one. -/
def joined (parts : List Bytes) : Bytes := parts.flatten

/-- 2.8: the parameters, and the construction as an algorithm of RFC 5116. -/
abbrev AEAD_CHACHA20_POLY1305 : Rfc5116.AEAD where
  K_LEN := 32
  P_MAX := P_MAX
  A_MAX := A_MAX
  N_MIN := 12
  N_MAX := 12
  C_MAX := P_MAX + 16
  C_LEN p := p + 16
  encrypt K N P A h := first _ (Context.seal ⟨K, first 12 N, ⟨A, h.2.2.2⟩⟩ ⟨P, h.2.2.1⟩)
    (by simp [Context.seal, Context.cipher])
  decrypt K N A C h := (Context.unseal ⟨K, first 12 N, ⟨A, h.2.2.1⟩⟩ C).toOption.map (·.val)

/-- 5: the entry in the registry. -/
def entry : Nat × Rfc5116.AEAD := (29, AEAD_CHACHA20_POLY1305)

end Standards.Rfc8439Second
