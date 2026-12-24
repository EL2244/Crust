import Standards.Fips197.Fast

/-!
# RFC 3394, Advanced Encryption Standard (AES) Key Wrap Algorithm (September 2002), second text

In the notation of 2.1, `B1 ^ B2` is `B1 ^^^ B2` and `B1 | B2` is `B1 ++ B2`. The input or output
`{P1, …, Pn}` is a vector, in which `P[i]` of the text has the index `i - 1`. `R[0]` is not used.
-/
namespace Standards.Rfc3394Second
open Fips197 (Combination CIPHER INVCIPHER KEYEXPANSION)

variable {Nk Nr : Nat} [Combination Nk Nr] (K : Vector Byte (4 * Nk)) {n : Nat}

/-- 2.1: `AES(K, W)`, `AES-1(K, W)`, `MSB(j, W)` and `LSB(j, W)`. -/
def AES (W : BitVec 128) : BitVec 128 :=
  .ofNat 128 (natOfBytesBE (CIPHER (bytesBE (n := 16) W) Nr (KEYEXPANSION Nk K)))

def AES' (W : BitVec 128) : BitVec 128 :=
  .ofNat 128 (natOfBytesBE (INVCIPHER (bytesBE (n := 16) W) Nr (KEYEXPANSION Nk K)))

def MSB {w : Nat} (j : Nat) (W : BitVec w) (_h : j ≤ w := by bound) : BitVec j := W.extractLsb' (w - j) j

def LSB {w : Nat} (j : Nat) (W : BitVec w) (_h : j ≤ w := by bound) : BitVec j := W.extractLsb' 0 j

/-- 2.2.3.1. -/
def defaultIV : BitVec 64 := 0xA6A6A6A6A6A6A6A6

/-- 2.2.1: the description by shifting. -/
def wrap (P : Vector (BitVec 64) n) (IV := defaultIV) (_h : 2 ≤ n := by bound) : Vector (BitVec 64) (n + 1) := Id.run do
  -- 1.
  let mut A := IV
  let mut R : Vector (BitVec 64) (n + 1) := .replicate _ 0
  for ⟨i, _⟩ in between 1 n do
    R := R.set i P[i - 1]
  -- 2.
  let s := 6 * n
  for ⟨t, _⟩ in between 1 s do
    let (A', R') := (A, R)
    A := MSB 64 (AES K (A' ++ R'[1])) ^^^ .ofNat 64 t
    for ⟨i, _⟩ in between 1 (n - 1) do
      R := R.set i R'[i + 1]
    R := R.set n (LSB 64 (AES K (A' ++ R'[1])))
  -- 3.
  return R.set 0 A

/-- 2.2.1: the description by indexing. -/
def Indexed.wrap (P : Vector (BitVec 64) n) (IV := defaultIV) (_h : 2 ≤ n := by bound) :
    Vector (BitVec 64) (n + 1) := Id.run do
  -- 1.
  let mut A := IV
  let mut R : Vector (BitVec 64) (n + 1) := .replicate _ 0
  for ⟨i, _⟩ in between 1 n do
    R := R.set i P[i - 1]
  -- 2.
  for ⟨j, _⟩ in between 0 5 do
    for ⟨i, _⟩ in between 1 n do
      let B := AES K (A ++ R[i])
      let t := n * j + i
      A := MSB 64 B ^^^ .ofNat 64 t
      R := R.set i (LSB 64 B)
  -- 3.
  return R.set 0 A

/-- 2.2.2: the first two steps of the description by shifting, which give `A[0]` and `R[0]`. -/
def registers (C : Vector (BitVec 64) (n + 1)) (_h : 2 ≤ n := by bound) :
    BitVec 64 × Vector (BitVec 64) (n + 1) := Id.run do
  -- 1.
  let s := 6 * n
  let mut A := C[0]
  let mut R : Vector (BitVec 64) (n + 1) := .replicate _ 0
  for ⟨i, _⟩ in between 1 n do
    R := R.set i C[i]
  -- 2.
  for ⟨t, _⟩ in (between 1 s).reverse do
    let (A', R') := (A, R)
    A := MSB 64 (AES' K ((A' ^^^ .ofNat 64 t) ++ R'[n]))
    R := R.set 1 (LSB 64 (AES' K ((A' ^^^ .ofNat 64 t) ++ R'[n])))
    for ⟨i, _⟩ in between 2 n do
      R := R.set i R'[i - 1]
  return (A, R)

/-- 2.2.2: the first two steps of the description by indexing. -/
def Indexed.registers (C : Vector (BitVec 64) (n + 1)) (_h : 2 ≤ n := by bound) :
    BitVec 64 × Vector (BitVec 64) (n + 1) := Id.run do
  -- 1.
  let mut A := C[0]
  let mut R : Vector (BitVec 64) (n + 1) := .replicate _ 0
  for ⟨i, _⟩ in between 1 n do
    R := R.set i C[i]
  -- 2.
  for ⟨j, _⟩ in (between 0 5).reverse do
    for ⟨i, _⟩ in (between 1 n).reverse do
      let t := n * j + i
      let B := AES' K ((A ^^^ .ofNat 64 t) ++ R[i])
      A := MSB 64 B
      R := R.set i (LSB 64 B)
  return (A, R)

/-- 2.2.2: `P[i] = R[i]` for `i` from 1 to `n`. -/
def plaintext (R : Vector (BitVec 64) (n + 1)) : Vector (BitVec 64) n := .ofFn fun i => R[i.val + 1]

/-- 2.2.2: the description by shifting. `IV` is the expected value of 2.2.3, and the error is `none`. -/
def unwrap (C : Vector (BitVec 64) (n + 1)) (IV := defaultIV) (_h : 2 ≤ n := by bound) :
    Option (Vector (BitVec 64) n) :=
  let (A, R) := registers K C
  -- 3.
  if A = IV then some (plaintext R) else none

/-- 2.2.2: the description by indexing. -/
def Indexed.unwrap (C : Vector (BitVec 64) (n + 1)) (IV := defaultIV) (_h : 2 ≤ n := by bound) :
    Option (Vector (BitVec 64) n) :=
  let (A, R) := Indexed.registers K C
  -- 3.
  if A = IV then some (plaintext R) else none

/-- 3. -/
def aes : List Nat := [2, 16, 840, 1, 101, 3, 4, 1]
def id_aes128_wrap : List Nat := aes ++ [5]
def id_aes192_wrap : List Nat := aes ++ [25]
def id_aes256_wrap : List Nat := aes ++ [45]

end Standards.Rfc3394Second
