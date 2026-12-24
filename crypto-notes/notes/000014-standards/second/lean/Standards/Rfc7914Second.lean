import Standards.Rfc8018Second

/-!
# RFC 7914, The scrypt Password-Based Key Derivation Function (August 2016), second text

A block of 64 octets is the little-endian number that it represents. The state of Salsa20/8 Core is a matrix,
and its eight rounds are one round on columns, each followed by a transposition. The loops of Sections 4 and 5
are recurrences.
-/
namespace Standards.Rfc7914Second
open Rfc8018Second

variable {r : Nat}

/-! ## 2 scrypt parameters -/

/-- 2: `N = 2^e`. -/
structure Cost (r : Nat) where
  e : Nat
  bounds : 0 < e ∧ e < 16 * r

def Cost.N (c : Cost r) : Positive := ⟨2 ^ c.e, Nat.two_pow_pos _⟩

structure Parameters where
  r : Nat
  cost : Cost r
  p : Positive
  dkLen : Positive
  p_le : p * (128 * r) ≤ (2 ^ 32 - 1) * 32
  dkLen_le : dkLen.val ≤ (2 ^ 32 - 1) * 32

/-- 2: the parameters with these values, if they are within the bounds. -/
def Parameters.of (N r p dkLen : Nat) : Option Parameters :=
  if h : (N = 2 ^ N.log2 ∧ 0 < N.log2 ∧ N.log2 < 16 * r) ∧ (0 < p ∧ p * (128 * r) ≤ (2 ^ 32 - 1) * 32) ∧
      0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32 then
    some ⟨r, ⟨N.log2, h.1.2⟩, ⟨p, h.2.1.1⟩, ⟨dkLen, h.2.2.1⟩, h.2.1.2, h.2.2.2⟩
  else none

/-! ## 3 The Salsa20/8 Core function -/

/-- 3. The word `x[4 * i + j]` is in row `i` and column `j`. -/
abbrev Block := BitVec 512
abbrev Word := BitVec 32
abbrev Matrix := Vector (Vector Word 4) 4

def matrix (X : Block) : Matrix := .ofFn fun i => .ofFn fun j => X.extractLsb' (32 * (4 * i.val + j.val)) 32

def number (x : Matrix) : Block := x.flatten.foldr (fun w X => X <<< 32 ||| w.setWidth 512) 0

/-- 3: one quarter of a round, on the words of a column from the diagonal downwards. -/
def quarter (y : Vector Word 4) : Vector Word 4 :=
  let z1 := y[1] ^^^ (y[0] + y[3]).rotateLeft 7
  let z2 := y[2] ^^^ (z1 + y[0]).rotateLeft 9
  let z3 := y[3] ^^^ (z2 + z1).rotateLeft 13
  let z0 := y[0] ^^^ (z3 + z2).rotateLeft 18
  #v[z0, z1, z2, z3]

/-- 3: `quarter` on each column `j`, which becomes row `j`. The sums and differences of indices wrap. -/
def round (x : Matrix) : Matrix :=
  .ofFn fun j =>
    let z := quarter (.ofFn fun d => x[j + d][j])
    .ofFn fun i => z[i - j]

def Salsa (X : Block) : Block :=
  let x := matrix X
  number (Vector.zipWith (Vector.zipWith (· + ·)) (Nat.repeat round 8 x) x)

/-! ## 4 The scryptBlockMix algorithm -/

/-- 4: `128 * r` octets as `2 * r` blocks. -/
abbrev Blocks (r : Nat) := Vector Block (2 * r)

def Blocks.ofOctets (X : Vector Byte (128 * r)) : Blocks r :=
  .ofFn fun i => .ofNat 512 (natOfBytesLE (Vector.ofFn fun a : Fin 64 => X[64 * i.val + a.val]))

def Blocks.octets (B : Blocks r) : Vector Byte (128 * r) := (B.flatMap (bytesLE (n := 64))).cast (by omega)

/-- 4: the place in `Y` from which `B'[a]` comes. -/
def shuffle (a : Fin (2 * r)) : Fin (2 * r) :=
  if h : a < r then ⟨2 * a, by omega⟩ else ⟨2 * (a - r) + 1, by omega⟩

/-- 4: `X[i + 1]` is `Y[i]`. -/
def scryptBlockMix (B : Blocks r) (h : 0 < r := by bound) : Blocks r :=
  -- 1., 2.
  let X := first (2 * r + 1) (B.toList.scanl (fun X B => Salsa (X ^^^ B)) B[2 * r - 1])
  -- 3.
  .ofFn fun a => X[(shuffle a).val + 1]

/-! ## 5 The scryptROMix algorithm -/

/-- 5. -/
def Integerify (X : Blocks r) (h : 0 < r := by bound) : Nat := X[2 * r - 1].toNat

def scryptROMix (cost : Cost r) (B : Blocks r) : Blocks r :=
  have : 0 < r := by have := cost.bounds; omega
  let N := cost.N
  -- 1., 2.
  let V := orbit (scryptBlockMix ·) B N
  -- 3., 4.
  Nat.repeat (fun X => scryptBlockMix (Vector.zipWith (· ^^^ ·) X V[(Integerify X mod N).val])) N V[N.val]

/-! ## 6 The scrypt algorithm -/

/-- 6. -/
def PBKDF2_HMAC_SHA256 : KDF := PBKDF2 (HMAC Fips180.SHA256.bytes)

def scrypt (x : Parameters) (S P : Bytes) : Result (Vector Byte x.dkLen) := do
  -- 1.
  let B ← PBKDF2_HMAC_SHA256 P S ⟨1, by decide⟩
    ⟨x.p * (128 * x.r), Nat.mul_pos x.p.2 (by have := x.cost.bounds; omega)⟩
  -- 2.
  let B' : Vector (Vector Byte (128 * x.r)) x.p := .ofFn fun i =>
    (scryptROMix x.cost (.ofOctets (.ofFn fun a => B[i.val * (128 * x.r) + a.val]'(by
      have := Nat.mul_le_mul_right (128 * x.r) i.isLt; simp [Nat.succ_mul] at *; omega)))).octets
  -- 3.
  PBKDF2_HMAC_SHA256 P B'.flatten ⟨1, by decide⟩ x.dkLen

/-! ## 7 ASN.1 syntax -/

/-- 7. -/
def id_scrypt : X690.OID := [1, 3, 6, 1, 4, 1, 11591, 4, 11]

structure scrypt_params where
  salt : Bytes
  costParameter : Positive
  blockSize : Positive
  parallelizationParameter : Positive
  keyLength : Option Positive

def scrypt_params.read : Reader scrypt_params := SEQUENCE do
  let salt ← component OCTET_STRING
  let costParameter ← component INTEGER.positive
  let blockSize ← component INTEGER.positive
  let parallelizationParameter ← component INTEGER.positive
  let keyLength ← OPTIONAL INTEGER.positive
  return {salt, costParameter, blockSize, parallelizationParameter, keyLength}

/-- 7: the set of RFC 8018 with its extension. -/
def PBES2_KDFs : List Object := KDFs ++ [identified scrypt_params.read id_scrypt]

/-- 7: what an identifier in that set conveys. -/
def derivation (a : Algorithm) : Option Derivation :=
  if a.algorithm = id_scrypt then do
    let s ← scrypt_params.read (← a.parameters)
    let x ← Parameters.of s.costParameter s.blockSize s.parallelizationParameter 1
    return ⟨s.keyLength, fun dkLen P =>
      if h : dkLen.val ≤ (2 ^ 32 - 1) * 32 then scrypt {x with dkLen, dkLen_le := h} s.salt P
      else throw .derivedKeyTooLong⟩
  else a.derivation

end Standards.Rfc7914Second
