import Standards.Basic

/-!
# SP 800-232, Ascon-Based Lightweight Cryptography Standards, second text

In the notation of Table 4, `0^s` is `zeros s`, `|X|` is `X.length`, `‖` is `++`, `⊕` is `^^^` and `⋙` is
`rotateRight`. A name with a tilde ends in `'`, and `λ` is `lam`. The algorithms have no step numbers, so comments
give the numbers of the equations.
-/
namespace Standards.Sp800232Second

/-! ## 2 Preliminaries -/

/-- Table 4: `X_[i:j]`, whose length `n` comes from the place of use. -/
def sub {n : Nat} (X : Bits) (i : Nat) (j : Int) (h : j < X.length ∧ n = (j + 1 - i).toNat := by bound) :
    Vector Bool n :=
  first n (X.drop i)

/-- The string of the single bit 1. -/
abbrev one : Vector Bool 1 := #v[1]

/-- Table 4: `int64(x)`, with the least significant bit first as in A.1. -/
def int64 (x : Nat) (h : x < 2 ^ 64 := by bound) : Vector Bool 64 := bitsLsb (BitVec.ofNatLT x h)

/-- Algorithm 1. -/
def parse (X : Bits) (r : Nat) [NeZero r] : Vector (Vector Bool r) (X.length / r) × Vector Bool (X.length % r) :=
  let ℓ := X.length / r
  have : ℓ * r + X.length % r = X.length := Nat.div_add_mod' ..
  (.ofFn fun i : Fin ℓ => sub X (i * r) ((i + 1) * r - 1) (by
      have := Nat.mul_le_mul_right r i.isLt; simp only [Nat.succ_mul, Int.add_mul] at *; omega),
    sub X (ℓ * r) (X.length - 1))

/-- The length that Algorithm 2 reaches. -/
theorem length_pad (m r : Nat) [NeZero r] : m + 1 + (-m - 1 : Int) mod r = r * (m / r + 1) := by
  have := Nat.mod_lt m (Nat.pos_of_neZero r); have := Nat.div_add_mod m r
  have : (-m - 1 : Int) % r = r - 1 - (m % r : Nat) :=
    ((Int.ediv_emod_unique (q := -(m / r : Nat) - 1) (by omega)).2 (by grind)).2
  simp only [Standards.mod, Nat.mul_succ]; omega

/-- Algorithm 2. -/
def pad (X : Bits) (r : Nat) [NeZero r] : Vector Bool (r * (X.length / r + 1)) :=
  let j := (-X.length - 1) mod r
  (first X.length X ++ one ++ zeros j).cast (length_pad ..)

/-! ## 3 Ascon permutations -/

/-- 3.1: the state as five words, and as the string of A, where bit `64 i + j` is `s_(i,j)`. -/
abbrev Word := BitVec 64
abbrev Words := Vector Word 5
abbrev State := Vector Bool 320

/-- A.1: the integer whose least significant bit is the first of the string. -/
def word (X : Vector Bool 64) : Word := .ofNat 64 (natOfBitsLsb X)

/-- Equation 2. -/
def toState (S : Words) : State := bitsLsb S[0] ++ bitsLsb S[1] ++ bitsLsb S[2] ++ bitsLsb S[3] ++ bitsLsb S[4]

def toWords (S : State) : Words := .ofFn fun i => word (sub S (64 * i) (64 * i + 63))

/-- Table 5. -/
def const : Vector Word 16 :=
  #v[0x3c, 0x2d, 0x1e, 0x0f, 0xf0, 0xe1, 0xd2, 0xc3, 0xb4, 0xa5, 0x96, 0x87, 0x78, 0x69, 0x5a, 0x4b]

/-- Equation 3. -/
def c (rnd : Nat) (i : Fin rnd) (h : rnd ≤ 16 := by bound) : Word := const[16 - rnd + i]

/-- Equation 4. -/
def p_C (cᵢ : Word) (S : Words) : Words := S.set 2 (S[2] ^^^ cᵢ)

/-- Table 6. -/
def SBOX (x : Vector Bool 5) : Vector Bool 5 :=
  let table : Vector (BitVec 5) 32 :=
    #v[0x04, 0x0b, 0x1f, 0x14, 0x1a, 0x15, 0x09, 0x02, 0x1b, 0x05, 0x08, 0x12, 0x1d, 0x03, 0x06, 0x1c,
       0x1e, 0x13, 0x07, 0x0e, 0x00, 0x0d, 0x11, 0x18, 0x10, 0x0c, 0x01, 0x19, 0x16, 0x0a, 0x0f, 0x17]
  bitsMsb table[natOfBitsMsb x mod 32]

/-- Equation 5. -/
def p_S (S : Words) : Words :=
  let y : Vector (Vector Bool 5) 64 := .ofFn fun j => SBOX #v[S[0][j], S[1][j], S[2][j], S[3][j], S[4][j]]
  .ofFn fun i => word (.ofFn fun j => y[j][i])

/-- Equations 8 to 12. -/
def Sigma0 (S₀ : Word) : Word := S₀ ^^^ S₀.rotateRight 19 ^^^ S₀.rotateRight 28
def Sigma1 (S₁ : Word) : Word := S₁ ^^^ S₁.rotateRight 61 ^^^ S₁.rotateRight 39
def Sigma2 (S₂ : Word) : Word := S₂ ^^^ S₂.rotateRight 1 ^^^ S₂.rotateRight 6
def Sigma3 (S₃ : Word) : Word := S₃ ^^^ S₃.rotateRight 10 ^^^ S₃.rotateRight 17
def Sigma4 (S₄ : Word) : Word := S₄ ^^^ S₄.rotateRight 7 ^^^ S₄.rotateRight 41

/-- 3.4. -/
def p_L (S : Words) : Words := #v[Sigma0 S[0], Sigma1 S[1], Sigma2 S[2], Sigma3 S[3], Sigma4 S[4]]

/-- Equation 1, for the round with the constant `cᵢ`. -/
def p (cᵢ : Word) : Words → Words := p_L ∘ p_S ∘ p_C cᵢ

/-- 3: `Ascon-p[rnd]`. -/
def Ascon_p (rnd : Nat) (S : State) (h : 1 ≤ rnd ∧ rnd ≤ 16 := by bound) : State := Id.run do
  let mut S := toWords S
  for i in List.finRange rnd do
    S := p (c rnd i) S
  return toState S

/-- The state after `S_[i:j] ← Y`. -/
def assign {n : Nat} (S : State) (i : Nat) (j : Int) (Y : Vector Bool n) (h : n = j + 1 - i := by bound) : State :=
  .ofFn fun k => if h : i ≤ k ∧ k ≤ j then Y[k - i] else S[k]

/-! ## 4 Ascon-AEAD128 -/

/-- Algorithm 3. Blocks of `C` are zero until the loop sets them. -/
def Ascon_AEAD128.enc (K N : Vector Bool 128) (A P : Bits) : Vector Bool P.length × Vector Bool 128 := Id.run do
  -- (15) to (17)
  let IV := int64 0x00001000808c0001
  let mut S : State := IV ++ K ++ N
  S := Ascon_p 12 S
  S := S ^^^ (zeros 192 ++ K)
  if A.length > 0 then
    -- (18), (19)
    let m := A.length / 128
    let (A, A') := parse A 128
    let A := A.push ((pad A' 128).cast (by bound))
    -- (20), (21)
    for i in List.finRange (m + 1) do
      S := Ascon_p 8 ((sub S 0 127 ^^^ A[i]) ++ sub (n := 192) S 128 319)
  -- (22)
  S := S ^^^ (zeros 319 ++ one)
  -- (23)
  let n := P.length / 128
  let ℓ := P.length % 128
  let (P, P') := parse P 128
  let mut C : Vector (Vector Bool 128) n := .replicate n (zeros 128)
  -- (24) to (26)
  for i in List.finRange n do
    S := assign S 0 127 (sub S 0 127 ^^^ P[i])
    C := C.set i (sub S 0 127)
    S := Ascon_p 8 S
  -- (27), (28)
  S := assign S 0 127 (sub (n := 128) S 0 127 ^^^ (pad P' 128).cast (by bound))
  let C' : Vector Bool ℓ := sub S 0 (ℓ - 1)
  -- (30) to (32)
  S := Ascon_p 12 (S ^^^ (zeros 128 ++ K ++ zeros 64))
  let T := sub S 192 319 ^^^ K
  -- (29)
  return ((C.flatten ++ C').cast (by omega), T)

/-- 4.3: R4, the lengths of tags. -/
abbrev IsTagLength (lam : Nat) : Prop := 32 ≤ lam ∧ lam ≤ 128

/-- 4.2.1. -/
def truncate (T : Vector Bool 128) (lam : Nat) (h : IsTagLength lam := by bound) : Vector Bool lam :=
  sub T 0 (lam - 1)

/-- Algorithm 4, for a tag of `λ` bits as in 4.2.1. Blocks of `P` are zero until the loop sets them, and fail is
`none`. -/
def Ascon_AEAD128.dec {lam : Nat} (K N : Vector Bool 128) (A C : Bits) (T : Vector Bool lam)
    (h : IsTagLength lam := by bound) : Option (Vector Bool C.length) := Id.run do
  -- (33) to (35)
  let IV := int64 0x00001000808c0001
  let mut S : State := IV ++ K ++ N
  S := Ascon_p 12 S
  S := S ^^^ (zeros 192 ++ K)
  if A.length > 0 then
    -- (36), (37)
    let m := A.length / 128
    let (A, A') := parse A 128
    let A := A.push ((pad A' 128).cast (by bound))
    -- (38), (39)
    for i in List.finRange (m + 1) do
      S := Ascon_p 8 ((sub S 0 127 ^^^ A[i]) ++ sub (n := 192) S 128 319)
  -- (40)
  S := S ^^^ (zeros 319 ++ one)
  -- (41)
  let n := C.length / 128
  let ℓ := C.length % 128
  let (C, C') := parse C 128
  let mut P : Vector (Vector Bool 128) n := .replicate n (zeros 128)
  -- (42) to (44)
  for i in List.finRange n do
    P := P.set i (sub S 0 127 ^^^ C[i])
    S := assign S 0 127 C[i]
    S := Ascon_p 8 S
  -- (45), (47), (46)
  let P' := sub S 0 (ℓ - 1) ^^^ C'
  S := assign S ℓ 127 (sub (n := 1 + (127 - ℓ)) S ℓ 127 ^^^ (one ++ zeros (127 - ℓ)))
  S := assign S 0 (ℓ - 1) C'
  -- (49) to (51)
  S := Ascon_p 12 (S ^^^ (zeros 128 ++ K ++ zeros 64))
  let T' := sub S 192 319 ^^^ K
  if truncate T' lam = T then
    -- (48)
    return some ((P.flatten ++ P').cast (by omega))
  else
    return none

/-- Equation 52, where `KK'` is `K₁ ‖ K₂`. -/
def E (KK' : Vector Bool 256) (N : Vector Bool 128) (A P : Bits) : Vector Bool P.length × Vector Bool 128 :=
  let K := sub KK' 0 127
  let K' := sub KK' 128 255
  Ascon_AEAD128.enc K (N ^^^ K') A P

/-- Equation 53. -/
def D {lam : Nat} (KK' : Vector Bool 256) (N : Vector Bool 128) (A C : Bits) (T : Vector Bool lam)
    (h : IsTagLength lam := by bound) : Option (Vector Bool C.length) :=
  let K := sub KK' 0 127
  let K' := sub KK' 128 255
  Ascon_AEAD128.dec K (N ^^^ K') A C T

/-! ## 5 Hash and extendable output functions

Blocks of `H` are zero until a step sets them. -/

/-- Algorithm 5. -/
def Ascon_Hash256 (M : Bits) : Vector Bool 256 := Id.run do
  -- (54)
  let IV := int64 0x0000080100cc0002
  let mut S := Ascon_p 12 (IV ++ zeros 256)
  -- (55), (56)
  let n := M.length / 64
  let (M, M') := parse M 64
  let M := M.push ((pad M' 64).cast (by bound))
  -- (57), (58)
  for i in List.finRange n do
    S := assign S 0 63 (sub S 0 63 ^^^ M[i])
    S := Ascon_p 12 S
  S := assign S 0 63 (sub S 0 63 ^^^ M[n])
  -- (59)
  S := Ascon_p 12 S
  let mut H : Vector (Vector Bool 64) 4 := .replicate 4 (zeros 64)
  -- (60), (61)
  for i in List.finRange 3 do
    H := H.set i (sub S 0 63)
    S := Ascon_p 12 S
  -- (62), (63)
  H := H.set 3 (sub S 0 63)
  return H[0] ++ H[1] ++ H[2] ++ H[3]

/-- Algorithm 6. -/
def Ascon_XOF128 (M : Bits) (L : Nat) (_hL : L > 0 := by bound) : Vector Bool L := Id.run do
  -- (64)
  let IV := int64 0x0000080000cc0003
  let mut S := Ascon_p 12 (IV ++ zeros 256)
  -- (65), (66)
  let n := M.length / 64
  let (M, M') := parse M 64
  let M := M.push ((pad M' 64).cast (by bound))
  -- (67), (68)
  for i in List.finRange n do
    S := assign S 0 63 (sub S 0 63 ^^^ M[i])
    S := Ascon_p 12 S
  S := assign S 0 63 (sub S 0 63 ^^^ M[n])
  -- (69)
  S := Ascon_p 12 S
  let h := ceilDiv L 64 - 1
  let mut H : Vector (Vector Bool 64) (h + 1) := .replicate _ (zeros 64)
  -- (70), (71)
  for i in List.finRange h do
    H := H.set i (sub S 0 63)
    S := Ascon_p 12 S
  -- (72) to (74)
  H := H.set h (sub S 0 63)
  let H' := H.flatten
  return sub H' 0 (L - 1) (by simp [H', h, ceilDiv]; omega)

/-- Algorithm 7. -/
def Ascon_CXOF128 (M : Bits) (L : Nat) (Z : Bits) (_h : L > 0 ∧ Z.length ≤ 2048 := by bound) :
    Vector Bool L := Id.run do
  let IV := int64 0x0000080000cc0004
  let mut S := Ascon_p 12 (IV ++ zeros 256)
  let Z₀ := int64 Z.length
  let m := Z.length / 64 + 1
  let (Z, Z') := parse Z 64
  let Z := (#v[Z₀] ++ Z).push ((pad Z' 64).cast (by bound))
  for i in List.finRange (m + 1) do
    S := assign S 0 63 (sub S 0 63 ^^^ Z[i])
    S := Ascon_p 12 S
  let n := M.length / 64
  let (M, M') := parse M 64
  let M := M.push ((pad M' 64).cast (by bound))
  for i in List.finRange n do
    S := assign S 0 63 (sub S 0 63 ^^^ M[i])
    S := Ascon_p 12 S
  S := assign S 0 63 (sub S 0 63 ^^^ M[n])
  S := Ascon_p 12 S
  let h := ceilDiv L 64 - 1
  let mut H : Vector (Vector Bool 64) (h + 1) := .replicate _ (zeros 64)
  for i in List.finRange h do
    H := H.set i (sub S 0 63)
    S := Ascon_p 12 S
  H := H.set h (sub S 0 63)
  let H' := H.flatten
  return sub H' 0 (L - 1) (by simp [H', h, ceilDiv]; omega)

/-! ## A Implementation notes -/

/-- A.1: loading the words from bytes, and writing them to bytes. -/
def load (X : Vector Byte 40) : Words :=
  .ofFn fun i => .ofNat 64 (natOfBytesLE (Vector.ofFn fun j : Fin 8 => X[8 * i.val + j]))

def write (S : Words) : Vector Byte 40 :=
  bytesLE (n := 8) S[0] ++ bytesLE (n := 8) S[1] ++ bytesLE (n := 8) S[2] ++ bytesLE (n := 8) S[3] ++
    bytesLE (n := 8) S[4]

/-- A.2: padding, and the domain separation bit. -/
def padWord (x : Word) (n : Fin 8) : Word := x ^^^ (0x0000000000000001 <<< (8 * n.val))

def separate (S : Words) : Words := S.set 4 (S[4] ^^^ 0x8000000000000000)

/-! ## B Determination of the initial values -/

/-- Equation 79, where each field has its least significant bit first. -/
def IV (v : BitVec 8) (a b : BitVec 4) (t : BitVec 16) (r8 : BitVec 8) : Vector Bool 64 :=
  bitsLsb v ++ zeros 8 ++ bitsLsb a ++ bitsLsb b ++ bitsLsb t ++ bitsLsb r8 ++ zeros 16

/-- Table 13. -/
def Ascon_AEAD128.IV := Sp800232Second.IV 1 12 8 128 16
def Ascon_Hash256.IV := Sp800232Second.IV 2 12 12 256 8
def Ascon_XOF128.IV := Sp800232Second.IV 3 12 12 0 8
def Ascon_CXOF128.IV := Sp800232Second.IV 4 12 12 0 8

end Standards.Sp800232Second
