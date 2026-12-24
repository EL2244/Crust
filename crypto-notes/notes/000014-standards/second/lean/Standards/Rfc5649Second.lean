import Standards.Rfc3394Second

/-!
# RFC 5649, Advanced Encryption Standard (AES) Key Wrap with Padding Algorithm (August 2009), second text

In the notation of 2, `ENC` and `DEC` are `AES` and `AES'` of RFC 3394, and `V1 | V2` is `V1 ++ V2`.
`Q[i]` and `P[i]` of the text have the index `i - 1`.
-/
namespace Standards.Rfc5649Second
open Fips197 (Combination)
open Rfc3394Second (AES AES' MSB LSB aes)

variable {Nk Nr : Nat} [Combination Nk Nr] (K : Vector Byte (4 * Nk)) {n : Nat}

/-- 3: the alternative initial value for key data of `m` octets. -/
def AIV (m : Nat) (h : m < 2 ^ 32 := by bound) : BitVec 64 := 0xA65959A6#32 ++ BitVec.ofNatLT m h

/-- 4.2: `P[1] | P[2] | … | P[n]`. -/
def concat : {n : Nat} → Vector (BitVec 64) n → BitVec (64 * n)
  | 0, _ => 0
  | n + 1, P => concat P.pop ++ P[n]

/-- 3: the three checks on the register `A` and the output data `P`, which give the MLI or an error. -/
def check (A : BitVec 64) (P : Vector (BitVec 64) n) : Option {MLI : Nat // MLI ≤ 8 * n} :=
  -- 1.
  if MSB 32 A ≠ 0xA65959A6 then none else
  -- 2.
  if h : 8 * ((n : Int) - 1) < (LSB 32 A).toNat ∧ (LSB 32 A).toNat ≤ 8 * n then
    let MLI := (LSB 32 A).toNat
    -- 3.
    let b := 8 * n - MLI
    if LSB (8 * b) (concat P) = 0 then some ⟨MLI, h.2⟩ else none
  else none

/-- 4.1: the extended key wrapping process. -/
def wrap (Q : Bytes) (h : 1 ≤ Q.length ∧ Q.length < 2 ^ 32 := by bound) :
    Vector (BitVec 64) (ceilDiv Q.length 8 + 1) :=
  let m := Q.length
  -- 1.
  let r := if m % 8 ≠ 0 then 8 * (m / 8 + 1) else m
  let Q : Bytes := Q ++ .replicate (r - m) 0
  let n := r / 8
  have : Q.length = 8 * n ∧ 1 ≤ n := by simp [Q, n, r, m]; split <;> omega
  have same : n = ceilDiv m 8 := by simp only [n, r, ceilDiv]; split <;> omega
  let P : Vector (BitVec 64) n := .ofFn fun i =>
    let j := 8 * i.val
    Q[j] ++ Q[j + 1] ++ Q[j + 2] ++ Q[j + 3] ++ Q[j + 4] ++ Q[j + 5] ++ Q[j + 6] ++ Q[j + 7]
  -- 2.
  if h : Q.length = 8 then
    let C := AES K (AIV m ++ P[0])
    #v[MSB 64 C, LSB 64 C].cast (by rw [← same]; omega)
  else (Rfc3394Second.wrap K P (AIV m)).cast (by rw [← same])

/-- 4.2: the extended key unwrapping process. The error is `none`. -/
def unwrap (C : Vector (BitVec 64) (n + 1)) (_h : 1 ≤ n := by bound) : Option Bytes := do
  -- 1.
  let (A, P) : BitVec 64 × Vector (BitVec 64) n :=
    if h : n = 1 then
      let AP := AES' K (C[0] ++ C[1])
      (MSB 64 AP, #v[LSB 64 AP].cast h.symm)
    else
      let (A, R) := Rfc3394Second.registers K C
      (A, Rfc3394Second.plaintext R)
  -- 2.
  let MLI ← check A P
  -- 3.
  let ⟨m, _⟩ := MLI
  let P := concat P
  return (between 1 m).map fun ⟨i, _⟩ => LSB 8 (MSB (8 * i) P)

/-- 5. -/
def id_aes128_wrap_pad : List Nat := aes ++ [8]
def id_aes192_wrap_pad : List Nat := aes ++ [28]
def id_aes256_wrap_pad : List Nat := aes ++ [48]

end Standards.Rfc5649Second
