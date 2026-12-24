import Standards.Rfc5116

/-!
# RFC 10032, The AEGIS Authenticated Encryption Algorithms (September 2026), second text

Strings are arrays of bits, and a byte is its bits from the most significant, as in FIPS 197. In the notation of
section 2, `{}` is `[]`, `|x|` is `x.length`, `^` is `^^^`, `&` is `&&&` and `||` is `++`. The text keeps the state in
global variables. Here a function that reads the state takes it as its first argument, and one that modifies it
gives the new state as its first result. The steps have no numbers.
-/
namespace Standards.Rfc10032Second

/-! ## 2 Conventions and definitions -/

/-- 2: `a & b`. -/
scoped instance and {n : Nat} : AndOp (Vector Bool n) := ⟨Vector.zipWith (· && ·)⟩

/-- 2: the bits of `n` bytes. -/
def bits {n : Nat} (x : Vector Standards.Byte n) : Vector Bool (8 * n) := first _ (bitsOfBytesMsb x)

/-- 2. -/
def LE64 (x : Nat) (h : x < 2 ^ 64 := by bound) : Vector Bool 64 := bits (bytesLE (n := 8) (BitVec.ofNatLT x h))

def Byte (x : Nat) (h : x < 2 ^ 8 := by bound) : Vector Bool 8 := bitsMsb (BitVec.ofNatLT x h)

abbrev Zeros (n : Nat) : Vector Bool n := zeros n

def ZeroPad (x : Bits) (n : Nat) [NeZero n] : Vector Bool (ceilDiv x.length n * n) :=
  have := le_ceilDiv_mul x.length n
  first _ (x ++ Zeros (ceilDiv x.length n * n - x.length))

def Truncate (x : Bits) (n : Nat) (h : n ≤ x.length := by bound) : Vector Bool n := first n x

def Split (x : Bits) (n : Nat) [NeZero n] : Vector (Vector Bool n) (x.length / n) := .ofFn (block n x)

def Tail (x : Bits) (n : Nat) (h : n ≤ x.length := by bound) : Vector Bool n := first n (x.drop (x.length - n))

/-- 2: an AES block. -/
abbrev Block := Vector Bool 128

open Fips197 in
/-- 2: the round key is read into four words as a block is read into the four columns of the state. -/
def AESRound («in» rk : Block) : Block :=
  let state := toState (bytesOfBitsMsb «in»)
  let roundKey := columns (toState (bytesOfBitsMsb rk))
  bits (toBlock (ADDROUNDKEY (MIXCOLUMNS (SHIFTROWS (SUBBYTES state))) roundKey))

/-- 2: `F` modifies the state `S`. -/
def Repeat {σ : Type} (n : Nat) (F : σ → σ) (S : σ) : σ := Id.run do
  let mut S := S
  for _ in List.finRange n do
    S := F S
  return S

/-- 2. -/
def CtEq {n : Nat} (a b : Vector Bool n) : Bool := a = b

def C0 : Block :=
  bits #v[0x00, 0x01, 0x01, 0x02, 0x03, 0x05, 0x08, 0x0d, 0x15, 0x22, 0x37, 0x59, 0x90, 0xe9, 0x79, 0x62]

def C1 : Block :=
  bits #v[0xdb, 0x3d, 0x18, 0x55, 0x6d, 0xc2, 0x2f, 0xf1, 0x20, 0x11, 0x31, 0x42, 0x73, 0xb5, 0x28, 0xdd]

/-- 2: the lengths of a tag. -/
class TagLength (tag_len_bits : Nat) : Prop where
  mem : tag_len_bits = 128 ∨ tag_len_bits = 256

instance : TagLength 128 := ⟨by decide⟩
instance : TagLength 256 := ⟨by decide⟩

/-- 2: `t0, t1 = Split(x, n)`, for a string of two blocks. -/
def SplitInTwo (x : Bits) (n : Nat) [NeZero n] (h : x.length = 2 * n := by bound) : Vector Bool n × Vector Bool n :=
  let blocks : Vector (Vector Bool n) 2 := (Split x n).cast (by rw [h, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)])
  (blocks[0], blocks[1])

/-- 2: `ZeroPad(x, n)`, for a string that it pads to one block. -/
def ZeroPadBlock (x : Bits) (n : Nat) [NeZero n] (h : 0 < x.length ∧ x.length ≤ n := by bound) : Vector Bool n :=
  (ZeroPad x n).cast (by
    have := le_ceilDiv_mul x.length n; have := ceilDiv_le (m := x.length) (n := n) (k := 1) (by omega)
    cases e : ceilDiv x.length n <;> grind)

/-! ## 3 The AEGIS-128L algorithm -/

/-- 3, 4: the parameters that all variants share, in bytes. -/
abbrev P_MAX := 2 ^ 61 - 1
abbrev A_MAX := 2 ^ 61 - 1
abbrev C_MAX (tag_len_bits : Nat) := P_MAX + tag_len_bits / 8

/-- 3.1, 3.2: the lengths of `msg` or `ct` and of `ad`. -/
abbrev Lengths (msg ad : Bits) : Prop := msg.length ≤ 8 * P_MAX ∧ ad.length ≤ 8 * A_MAX

namespace AEGIS_128L

/-- 3. -/
abbrev State := Vector Block 8
abbrev K_LEN := 16
abbrev N_MAX := 16

/-- 3.3. -/
def Update (S : State) (M0 M1 : Block) : State := #v[
  AESRound S[7] (S[0] ^^^ M0),
  AESRound S[0] S[1],
  AESRound S[1] S[2],
  AESRound S[2] S[3],
  AESRound S[3] (S[4] ^^^ M1),
  AESRound S[4] S[5],
  AESRound S[5] S[6],
  AESRound S[6] S[7]]

/-- 3.4. -/
def Init (key : Vector Bool (8 * K_LEN)) (nonce : Vector Bool (8 * N_MAX)) : State :=
  let S : State := #v[key ^^^ nonce, C1, C0, C1, key ^^^ nonce, key ^^^ C0, key ^^^ C1, key ^^^ C0]
  Repeat 10 (Update · nonce key) S

/-- 3.5. -/
def Absorb (S : State) (ai : Vector Bool 256) : State :=
  let (t0, t1) := SplitInTwo ai 128
  Update S t0 t1

/-- 3.6. -/
def Enc (S : State) (xi : Vector Bool 256) : State × Vector Bool 256 :=
  let z0 := S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])
  let z1 := S[2] ^^^ S[5] ^^^ (S[6] &&& S[7])
  let (t0, t1) := SplitInTwo xi 128
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let S := Update S t0 t1
  let ci := out0 ++ out1
  (S, ci)

/-- 3.7. -/
def Dec (S : State) (ci : Vector Bool 256) : State × Vector Bool 256 :=
  let z0 := S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])
  let z1 := S[2] ^^^ S[5] ^^^ (S[6] &&& S[7])
  let (t0, t1) := SplitInTwo ci 128
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let S := Update S out0 out1
  let xi := out0 ++ out1
  (S, xi)

/-- 3.8. -/
def DecPartial {n : Nat} (S : State) (cn : Vector Bool n) (h : 0 < n ∧ n < 256 := by bound) :
    State × Vector Bool n :=
  let z0 := S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])
  let z1 := S[2] ^^^ S[5] ^^^ (S[6] &&& S[7])
  let (t0, t1) := SplitInTwo (ZeroPadBlock cn 256) 128
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let xn := Truncate (out0 ++ out1).toList n
  let (v0, v1) := SplitInTwo (ZeroPadBlock xn 256) 128
  let S := Update S v0 v1
  (S, xn)

/-- 3.9. -/
def Finalize (S : State) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits :=
  have := len.mem
  let t := S[2] ^^^ (LE64 ad_len_bits ++ LE64 msg_len_bits)
  let S := Repeat 7 (Update · t t) S
  if _ : tag_len_bits = 128 then
    (S[0] ^^^ S[1] ^^^ S[2] ^^^ S[3] ^^^ S[4] ^^^ S[5] ^^^ S[6]).cast (by omega)
  else
    ((S[0] ^^^ S[1] ^^^ S[2] ^^^ S[3]) ++ (S[4] ^^^ S[5] ^^^ S[6] ^^^ S[7])).cast (by omega)

/-- 3.1. Blocks of `ct` are zero until the loop sets them. -/
def Encrypt (tag_len_bits : Nat) [TagLength tag_len_bits] (msg ad : Bits) (key : Vector Bool (8 * K_LEN))
    (nonce : Vector Bool (8 * N_MAX)) (h : Lengths msg ad := by bound) :
    Vector Bool msg.length × Vector Bool tag_len_bits := Id.run do
  let mut S := Init key nonce
  let ad_blocks := Split (ZeroPad ad 256) 256
  for ai in ad_blocks.toList do
    S := Absorb S ai
  let msg_blocks := Split (ZeroPad msg 256) 256
  let n := (ZeroPad msg 256).toList.length / 256
  let mut ct := Vector.replicate n (Zeros 256)
  for i in List.finRange n do
    let (S', ci) := Enc S msg_blocks[i]
    S := S'
    ct := ct.set i ci
  let tag := Finalize S tag_len_bits ad.length msg.length
  return (Truncate ct.flatten msg.length (by simp [n, le_ceilDiv_mul]), tag)

/-- 3.2. The blocks of `msg` and its last bits `xn` are zero until a step sets them, and the error is `none`. -/
def Decrypt {tag_len_bits : Nat} [TagLength tag_len_bits] (ct : Bits) (tag : Vector Bool tag_len_bits) (ad : Bits)
    (key : Vector Bool (8 * K_LEN)) (nonce : Vector Bool (8 * N_MAX)) (h : Lengths ct ad := by bound) :
    Option (Vector Bool ct.length) := Id.run do
  let mut S := Init key nonce
  let ad_blocks := Split (ZeroPad ad 256) 256
  for ai in ad_blocks.toList do
    S := Absorb S ai
  let ct_blocks := Split ct 256
  let cn := Tail ct (ct.length % 256)
  let mut blocks := Vector.replicate (ct.length / 256) (Zeros 256)
  for i in List.finRange (ct.length / 256) do
    let (S', xi) := Dec S ct_blocks[i]
    S := S'
    blocks := blocks.set i xi
  let mut xn := Zeros (ct.length % 256)
  if _ : cn.toList ≠ [] then
    (S, xn) := DecPartial S cn
  let msg : Vector Bool ct.length := (blocks.flatten ++ xn).cast (by omega)
  let expected_tag := Finalize S tag_len_bits ad.length msg.toList.length
  if CtEq tag expected_tag = false then
    return none
  else
    return some msg

end AEGIS_128L

/-! ## 4 The AEGIS-256 algorithm -/

namespace AEGIS_256

/-- 4. -/
abbrev State := Vector Block 6
abbrev K_LEN := 32
abbrev N_MAX := 32

/-- 4.3. -/
def Update (S : State) (M : Block) : State := #v[
  AESRound S[5] (S[0] ^^^ M),
  AESRound S[0] S[1],
  AESRound S[1] S[2],
  AESRound S[2] S[3],
  AESRound S[3] S[4],
  AESRound S[4] S[5]]

/-- 4.4. -/
def Init (key : Vector Bool (8 * K_LEN)) (nonce : Vector Bool (8 * N_MAX)) : State :=
  let (k0, k1) := SplitInTwo key 128
  let (n0, n1) := SplitInTwo nonce 128
  let S : State := #v[k0 ^^^ n0, k1 ^^^ n1, C1, C0, k0 ^^^ C0, k1 ^^^ C1]
  Repeat 4 (fun S =>
    let S := Update S k0
    let S := Update S k1
    let S := Update S (k0 ^^^ n0)
    Update S (k1 ^^^ n1)) S

/-- 4.5. -/
def Absorb (S : State) (ai : Vector Bool 128) : State := Update S ai

/-- 4.6. -/
def Enc (S : State) (xi : Vector Bool 128) : State × Vector Bool 128 :=
  let z := S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])
  let S := Update S xi
  let ci := xi ^^^ z
  (S, ci)

/-- 4.7. -/
def Dec (S : State) (ci : Vector Bool 128) : State × Vector Bool 128 :=
  let z := S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])
  let xi := ci ^^^ z
  let S := Update S xi
  (S, xi)

/-- 4.8. -/
def DecPartial {n : Nat} (S : State) (cn : Vector Bool n) (h : 0 < n ∧ n < 128 := by bound) :
    State × Vector Bool n :=
  let z := S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])
  let t := ZeroPadBlock cn 128
  let out := t ^^^ z
  let xn := Truncate out.toList n
  let v := ZeroPadBlock xn 128
  let S := Update S v
  (S, xn)

/-- 4.9. -/
def Finalize (S : State) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits :=
  have := len.mem
  let t := S[3] ^^^ (LE64 ad_len_bits ++ LE64 msg_len_bits)
  let S := Repeat 7 (Update · t) S
  if _ : tag_len_bits = 128 then
    (S[0] ^^^ S[1] ^^^ S[2] ^^^ S[3] ^^^ S[4] ^^^ S[5]).cast (by omega)
  else
    ((S[0] ^^^ S[1] ^^^ S[2]) ++ (S[3] ^^^ S[4] ^^^ S[5])).cast (by omega)

/-- 4.1. Blocks of `ct` are zero until the loop sets them. -/
def Encrypt (tag_len_bits : Nat) [TagLength tag_len_bits] (msg ad : Bits) (key : Vector Bool (8 * K_LEN))
    (nonce : Vector Bool (8 * N_MAX)) (h : Lengths msg ad := by bound) :
    Vector Bool msg.length × Vector Bool tag_len_bits := Id.run do
  let mut S := Init key nonce
  let ad_blocks := Split (ZeroPad ad 128) 128
  for ai in ad_blocks.toList do
    S := Absorb S ai
  let msg_blocks := Split (ZeroPad msg 128) 128
  let n := (ZeroPad msg 128).toList.length / 128
  let mut ct := Vector.replicate n (Zeros 128)
  for i in List.finRange n do
    let (S', ci) := Enc S msg_blocks[i]
    S := S'
    ct := ct.set i ci
  let tag := Finalize S tag_len_bits ad.length msg.length
  return (Truncate ct.flatten msg.length (by simp [n, le_ceilDiv_mul]), tag)

/-- 4.2. The blocks of `msg` and its last bits `xn` are zero until a step sets them, and the error is `none`. -/
def Decrypt {tag_len_bits : Nat} [TagLength tag_len_bits] (ct : Bits) (tag : Vector Bool tag_len_bits) (ad : Bits)
    (key : Vector Bool (8 * K_LEN)) (nonce : Vector Bool (8 * N_MAX)) (h : Lengths ct ad := by bound) :
    Option (Vector Bool ct.length) := Id.run do
  let mut S := Init key nonce
  let ad_blocks := Split (ZeroPad ad 128) 128
  for ai in ad_blocks.toList do
    S := Absorb S ai
  let ct_blocks := Split ct 128
  let cn := Tail ct (ct.length % 128)
  let mut blocks := Vector.replicate (ct.length / 128) (Zeros 128)
  for i in List.finRange (ct.length / 128) do
    let (S', xi) := Dec S ct_blocks[i]
    S := S'
    blocks := blocks.set i xi
  let mut xn := Zeros (ct.length % 128)
  if _ : cn.toList ≠ [] then
    (S, xn) := DecPartial S cn
  let msg : Vector Bool ct.length := (blocks.flatten ++ xn).cast (by omega)
  let expected_tag := Finalize S tag_len_bits ad.length msg.toList.length
  if CtEq tag expected_tag = false then
    return none
  else
    return some msg

end AEGIS_256

/-! ## 5 Parallel modes

`V[j,i]` is `V[i][j]`, and `0..D` leaves out `D`. -/

/-- 5.1: a degree of parallelism. `Byte(D - 1)` bounds it. -/
class Degree (D : Nat) : Prop where
  bounds : 1 ≤ D ∧ D ≤ 256

instance : Degree 2 := ⟨by decide⟩
instance : Degree 4 := ⟨by decide⟩

instance (D : Nat) [deg : Degree D] : NeZero D := ⟨by have := deg.bounds; omega⟩

/-- 5.4.2, 5.5.2. -/
def ctx (D : Nat) [deg : Degree D] (i : Fin D) : Block :=
  have := deg.bounds
  ZeroPadBlock (Byte i ++ Byte (D - 1)).toList 128

/-- 5.4, 5.5: the string `x` after `x = {}` and `x = x || f i` for `i` in `0..D`. -/
def concat {D : Nat} (f : Fin D → Block) : Vector Bool (128 * D) := (Vector.ofFn f).flatten.cast (by omega)

/-- 5.2, 5.3: the functions of a parallel mode, with `k` bits of key and of nonce. -/
structure Mode (k : Nat) where
  R : Nat
  [pos : NeZero R]
  State : Type
  Init : (key nonce : Vector Bool k) → State
  Absorb : State → Vector Bool R → State
  Enc : State → Vector Bool R → State × Vector Bool R
  Dec : State → Vector Bool R → State × Vector Bool R
  DecPartial : {n : Nat} → State → Vector Bool n → 0 < n ∧ n < R → State × Vector Bool n
  Finalize : State → (tag_len_bits : Nat) → [TagLength tag_len_bits] → (ad_len_bits msg_len_bits : Nat) →
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) → Vector Bool tag_len_bits

attribute [instance] Mode.pos

/-- 5.2. Blocks of `ct` are zero until the loop sets them. -/
def Mode.Encrypt {k : Nat} (X : Mode k) (tag_len_bits : Nat) [TagLength tag_len_bits] (msg ad : Bits)
    (key nonce : Vector Bool k) (h : Lengths msg ad := by bound) :
    Vector Bool msg.length × Vector Bool tag_len_bits := Id.run do
  let mut V := X.Init key nonce
  let ad_blocks := Split (ZeroPad ad X.R) X.R
  for ai in ad_blocks.toList do
    V := X.Absorb V ai
  let msg_blocks := Split (ZeroPad msg X.R) X.R
  let n := (ZeroPad msg X.R).toList.length / X.R
  let mut ct := Vector.replicate n (Zeros X.R)
  for i in List.finRange n do
    let (V', ci) := X.Enc V msg_blocks[i]
    V := V'
    ct := ct.set i ci
  let tag := X.Finalize V tag_len_bits ad.length msg.length
  return (Truncate ct.flatten msg.length (by simp [n, Nat.pos_of_neZero, le_ceilDiv_mul]), tag)

/-- 5.3. The blocks of `msg` and its last bits `xn` are zero until a step sets them, and the error is `none`. -/
def Mode.Decrypt {k : Nat} (X : Mode k) {tag_len_bits : Nat} [TagLength tag_len_bits] (ct : Bits)
    (tag : Vector Bool tag_len_bits) (ad : Bits) (key nonce : Vector Bool k) (h : Lengths ct ad := by bound) :
    Option (Vector Bool ct.length) := Id.run do
  have := Nat.mod_lt ct.length (Nat.pos_of_neZero X.R)
  let mut V := X.Init key nonce
  let ad_blocks := Split (ZeroPad ad X.R) X.R
  for ai in ad_blocks.toList do
    V := X.Absorb V ai
  let ct_blocks := Split ct X.R
  let cn := Tail ct (ct.length % X.R) (Nat.mod_le ..)
  let mut blocks := Vector.replicate (ct.length / X.R) (Zeros X.R)
  for i in List.finRange (ct.length / X.R) do
    let (V', xi) := X.Dec V ct_blocks[i]
    V := V'
    blocks := blocks.set i xi
  let mut xn := Zeros (ct.length % X.R)
  if _ : cn.toList ≠ [] then
    (V, xn) := X.DecPartial V cn (by bound)
  let msg : Vector Bool ct.length := (blocks.flatten ++ xn).cast (Nat.div_add_mod' ..)
  let expected_tag := X.Finalize V tag_len_bits ad.length msg.toList.length
  if CtEq tag expected_tag = false then
    return none
  else
    return some msg

namespace AEGIS_128X
variable {D : Nat} [Degree D]

/-- 5.1. -/
abbrev R (D : Nat) := 256 * D
abbrev State (D : Nat) := Vector AEGIS_128L.State D

/-- 5.4.1. -/
def Update (V : State D) (M0 M1 : Vector Bool (128 * D)) : State D := Id.run do
  let m0 : Vector Block D := (Split M0 128).cast (by bound)
  let m1 : Vector Block D := (Split M1 128).cast (by bound)
  let mut V := V
  for i in List.finRange D do
    let V' : AEGIS_128L.State := #v[
      AESRound V[i][7] (V[i][0] ^^^ m0[i]),
      AESRound V[i][0] V[i][1],
      AESRound V[i][1] V[i][2],
      AESRound V[i][2] V[i][3],
      AESRound V[i][3] (V[i][4] ^^^ m1[i]),
      AESRound V[i][4] V[i][5],
      AESRound V[i][5] V[i][6],
      AESRound V[i][6] V[i][7]]
    V := V.set i V'
  return V

/-- 5.4.2. -/
def Init (D : Nat) [Degree D] (key nonce : Vector Bool 128) : State D :=
  let V : State D := .ofFn fun _ =>
    #v[key ^^^ nonce, C1, C0, C1, key ^^^ nonce, key ^^^ C0, key ^^^ C1, key ^^^ C0]
  let nonce_v := concat fun _ => nonce
  let key_v := concat fun _ => key
  Repeat 10 (fun V =>
    let V : State D := .ofFn fun i => (V[i].set 3 (V[i][3] ^^^ ctx D i)).set 7 (V[i][7] ^^^ ctx D i)
    Update V nonce_v key_v) V

/-- 5.4.3. -/
def Absorb (V : State D) (ai : Vector Bool (R D)) : State D :=
  let (t0, t1) := SplitInTwo ai (128 * D)
  Update V t0 t1

/-- 5.4.4. -/
def Enc (V : State D) (xi : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  let z0 := concat fun i : Fin D => V[i][1] ^^^ V[i][6] ^^^ (V[i][2] &&& V[i][3])
  let z1 := concat fun i : Fin D => V[i][2] ^^^ V[i][5] ^^^ (V[i][6] &&& V[i][7])
  let (t0, t1) := SplitInTwo xi (128 * D)
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let V := Update V t0 t1
  let ci := out0 ++ out1
  (V, ci.cast (by bound))

/-- 5.4.5. -/
def Dec (V : State D) (ci : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  let z0 := concat fun i : Fin D => V[i][1] ^^^ V[i][6] ^^^ (V[i][2] &&& V[i][3])
  let z1 := concat fun i : Fin D => V[i][2] ^^^ V[i][5] ^^^ (V[i][6] &&& V[i][7])
  let (t0, t1) := SplitInTwo ci (128 * D)
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let V := Update V out0 out1
  let xi := out0 ++ out1
  (V, xi.cast (by bound))

/-- 5.4.6. -/
def DecPartial {n : Nat} (V : State D) (cn : Vector Bool n) (h : 0 < n ∧ n < R D := by bound) :
    State D × Vector Bool n :=
  let z0 := concat fun i : Fin D => V[i][1] ^^^ V[i][6] ^^^ (V[i][2] &&& V[i][3])
  let z1 := concat fun i : Fin D => V[i][2] ^^^ V[i][5] ^^^ (V[i][6] &&& V[i][7])
  let (t0, t1) := SplitInTwo (ZeroPadBlock cn (R D)) (128 * D)
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let xn := Truncate (out0 ++ out1).toList n
  let (v0, v1) := SplitInTwo (ZeroPadBlock xn (R D)) (128 * D)
  let V := Update V v0 v1
  (V, xn)

/-- 5.4.7. -/
def Finalize (V : State D) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits := Id.run do
  have := len.mem
  let u := LE64 ad_len_bits ++ LE64 msg_len_bits
  let t := concat fun i : Fin D => V[i][2] ^^^ u
  let V := Repeat 7 (Update · t t) V
  if _ : tag_len_bits = 128 then
    let mut tag := Zeros 128
    for i in List.finRange D do
      let ti := V[i][0] ^^^ V[i][1] ^^^ V[i][2] ^^^ V[i][3] ^^^ V[i][4] ^^^ V[i][5] ^^^ V[i][6]
      tag := tag ^^^ ti
    return tag.cast (by omega)
  else
    let mut ti0 := Zeros 128
    let mut ti1 := Zeros 128
    for i in List.finRange D do
      ti0 := ti0 ^^^ V[i][0] ^^^ V[i][1] ^^^ V[i][2] ^^^ V[i][3]
      ti1 := ti1 ^^^ V[i][4] ^^^ V[i][5] ^^^ V[i][6] ^^^ V[i][7]
    return (ti0 ++ ti1).cast (by omega)

end AEGIS_128X

/-- 5.4. -/
abbrev AEGIS_128X (D : Nat) [Degree D] : Mode 128 :=
  open AEGIS_128X in
  { R := R D, State := State D, Init := Init D, Absorb, Enc, Dec, DecPartial := @DecPartial D _,
    Finalize := @Finalize D }

namespace AEGIS_256X
variable {D : Nat} [Degree D]

/-- 5.1. -/
abbrev R (D : Nat) := 128 * D
abbrev State (D : Nat) := Vector AEGIS_256.State D

/-- 5.5.1. -/
def Update (V : State D) (M : Vector Bool (R D)) : State D := Id.run do
  let m : Vector Block D := (Split M 128).cast (by bound)
  let mut V := V
  for i in List.finRange D do
    let V' : AEGIS_256.State := #v[
      AESRound V[i][5] (V[i][0] ^^^ m[i]),
      AESRound V[i][0] V[i][1],
      AESRound V[i][1] V[i][2],
      AESRound V[i][2] V[i][3],
      AESRound V[i][3] V[i][4],
      AESRound V[i][4] V[i][5]]
    V := V.set i V'
  return V

/-- 5.5.2: the loop that stands before each `Update`. -/
def addContext (V : State D) : State D :=
  .ofFn fun i => (V[i].set 3 (V[i][3] ^^^ ctx D i)).set 5 (V[i][5] ^^^ ctx D i)

/-- 5.5.2. -/
def Init (D : Nat) [Degree D] (key nonce : Vector Bool 256) : State D :=
  let (k0, k1) := SplitInTwo key 128
  let (n0, n1) := SplitInTwo nonce 128
  let V : State D := .ofFn fun _ => #v[k0 ^^^ n0, k1 ^^^ n1, C1, C0, k0 ^^^ C0, k1 ^^^ C1]
  let k0_v := concat fun _ => k0
  let k1_v := concat fun _ => k1
  let k0n0_v := concat fun _ => k0 ^^^ n0
  let k1n1_v := concat fun _ => k1 ^^^ n1
  Repeat 4 (fun V =>
    let V := Update (addContext V) k0_v
    let V := Update (addContext V) k1_v
    let V := Update (addContext V) k0n0_v
    Update (addContext V) k1n1_v) V

/-- 5.5.3. -/
def Absorb (V : State D) (ai : Vector Bool (R D)) : State D := Update V ai

/-- 5.5.4. -/
def Enc (V : State D) (xi : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  let z := concat fun i : Fin D => V[i][1] ^^^ V[i][4] ^^^ V[i][5] ^^^ (V[i][2] &&& V[i][3])
  let V := Update V xi
  let ci := xi ^^^ z
  (V, ci)

/-- 5.5.5. -/
def Dec (V : State D) (ci : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  let z := concat fun i : Fin D => V[i][1] ^^^ V[i][4] ^^^ V[i][5] ^^^ (V[i][2] &&& V[i][3])
  let xi := ci ^^^ z
  let V := Update V xi
  (V, xi)

/-- 5.5.6. -/
def DecPartial {n : Nat} (V : State D) (cn : Vector Bool n) (h : 0 < n ∧ n < R D := by bound) :
    State D × Vector Bool n :=
  let z := concat fun i : Fin D => V[i][1] ^^^ V[i][4] ^^^ V[i][5] ^^^ (V[i][2] &&& V[i][3])
  let t := ZeroPadBlock cn (R D)
  let out := t ^^^ z
  let xn := Truncate out.toList n
  let v := ZeroPadBlock xn (128 * D)
  let V := Update V v
  (V, xn)

/-- 5.5.7. -/
def Finalize (V : State D) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits := Id.run do
  have := len.mem
  let u := LE64 ad_len_bits ++ LE64 msg_len_bits
  let t := concat fun i : Fin D => V[i][3] ^^^ u
  let V := Repeat 7 (Update · t) V
  if _ : tag_len_bits = 128 then
    let mut tag := Zeros 128
    for i in List.finRange D do
      let ti := V[i][0] ^^^ V[i][1] ^^^ V[i][2] ^^^ V[i][3] ^^^ V[i][4] ^^^ V[i][5]
      tag := tag ^^^ ti
    return tag.cast (by omega)
  else
    let mut ti0 := Zeros 128
    let mut ti1 := Zeros 128
    for i in List.finRange D do
      ti0 := ti0 ^^^ V[i][0] ^^^ V[i][1] ^^^ V[i][2]
      ti1 := ti1 ^^^ V[i][3] ^^^ V[i][4] ^^^ V[i][5]
    return (ti0 ++ ti1).cast (by omega)

end AEGIS_256X

/-- 5.5. -/
abbrev AEGIS_256X (D : Nat) [Degree D] : Mode 256 :=
  open AEGIS_256X in
  { R := R D, State := State D, Init := Init D, Absorb, Enc, Dec, DecPartial := @DecPartial D _,
    Finalize := @Finalize D }

/-- 5.7. -/
abbrev AEGIS_128X2 := AEGIS_128X 2
abbrev AEGIS_128X4 := AEGIS_128X 4
abbrev AEGIS_256X2 := AEGIS_256X 2
abbrev AEGIS_256X4 := AEGIS_256X 4

/-! ## 6 Encoding (ct, tag) tuples -/

/-- 6. -/
def combined_ct {n tag_len_bits : Nat} (ct : Vector Bool n) (tag : Vector Bool tag_len_bits) :
    Vector Bool (n + tag_len_bits) :=
  ct ++ tag

/-! ## 7 AEGIS as a stream cipher -/

/-- 7, 10: the type of `Encrypt` and of `Decrypt` in a variant with `k` bits of key and of nonce. -/
abbrev Encryption (k tag_len_bits : Nat) := (msg ad : Bits) → (key nonce : Vector Bool k) → Lengths msg ad →
  Vector Bool msg.length × Vector Bool tag_len_bits

abbrev Decryption (k tag_len_bits : Nat) := (ct : Bits) → Vector Bool tag_len_bits → (ad : Bits) →
  (key nonce : Vector Bool k) → Lengths ct ad → Option (Vector Bool ct.length)

/-- 7. A nonce that is not specified is `none`. -/
def Stream {k tag_len_bits : Nat} (Encrypt : Encryption k tag_len_bits) (len : Nat) (key : Vector Bool k)
    (nonce : Option (Vector Bool k)) (h : len ≤ 8 * P_MAX := by bound) : Vector Bool len :=
  let nonce := match nonce with
    | some nonce => nonce
    | none => Zeros k
  if _ : len = 0 then
    #v[].cast (by omega)
  else
    let (stream, _) := Encrypt (Zeros len) [] key nonce (by bound)
    stream.cast (by bound)

/-! ## 8 AEGIS as a message authentication code -/

/-- 8.1. -/
def AEGIS_128L.Mac (tag_len_bits : Nat) [len : TagLength tag_len_bits] (data : Bits) (key nonce : Vector Bool 128)
    (h : data.length ≤ 8 * A_MAX := by bound) : Vector Bool tag_len_bits := Id.run do
  have := len.mem
  let mut S := Init key nonce
  let data_blocks := Split (ZeroPad data 256) 256
  for di in data_blocks.toList do
    S := Absorb S di
  return Finalize S tag_len_bits data.length tag_len_bits

/-- 8.2. -/
def AEGIS_256.Mac (tag_len_bits : Nat) [len : TagLength tag_len_bits] (data : Bits) (key nonce : Vector Bool 256)
    (h : data.length ≤ 8 * A_MAX := by bound) : Vector Bool tag_len_bits := Id.run do
  have := len.mem
  let mut S := Init key nonce
  let data_blocks := Split (ZeroPad data 128) 128
  for di in data_blocks.toList do
    S := Absorb S di
  return Finalize S tag_len_bits data.length tag_len_bits

namespace AEGIS_128X
variable {D : Nat} [deg : Degree D]

/-- 8.3.2: the steps up to the end of the loops that give `tags`. -/
def finalizeLanes (V : State D) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (data_len_bits : Nat)
    (h : data_len_bits < 2 ^ 64 := by bound) : State D × Bits := Id.run do
  have := len.mem
  let u := LE64 data_len_bits ++ LE64 tag_len_bits
  let t := concat fun i : Fin D => V[i][2] ^^^ u
  let V := Repeat 7 (Update · t t) V
  let mut tags := []
  if tag_len_bits = 128 then
    for i in List.finRange D do
      let ti := V[i][0] ^^^ V[i][1] ^^^ V[i][2] ^^^ V[i][3] ^^^ V[i][4] ^^^ V[i][5] ^^^ V[i][6]
      tags := tags ++ ti.toList
  else
    for ⟨i, _⟩ in between 1 (D - 1) do
      let ti0 := V[i][0] ^^^ V[i][1] ^^^ V[i][2] ^^^ V[i][3]
      let ti1 := V[i][4] ^^^ V[i][5] ^^^ V[i][6] ^^^ V[i][7]
      tags := tags ++ (ti0 ++ ti1).toList
  return (V, tags)

/-- 8.3.2. `R / 2` is `128 * D`. -/
def FinalizeMac (V : State D) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (data_len_bits : Nat)
    (h : data_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits := Id.run do
  have := len.mem
  have := deg.bounds
  let mut (V, tags) := finalizeLanes V tag_len_bits data_len_bits
  if D > 1 then
    for v in (Split tags 256).toList do
      let (x0, x1) := SplitInTwo v 128
      V := Absorb V ((ZeroPadBlock x0 (128 * D) ++ ZeroPadBlock x1 (128 * D)).cast (by bound))
    let u := LE64 D ++ LE64 tag_len_bits
    let t := ZeroPadBlock (V[0][2] ^^^ u).toList (128 * D)
    V := Repeat 7 (Update · t t) V
  if _ : tag_len_bits = 128 then
    return (V[0][0] ^^^ V[0][1] ^^^ V[0][2] ^^^ V[0][3] ^^^ V[0][4] ^^^ V[0][5] ^^^ V[0][6]).cast (by omega)
  else
    let t0 := V[0][0] ^^^ V[0][1] ^^^ V[0][2] ^^^ V[0][3]
    let t1 := V[0][4] ^^^ V[0][5] ^^^ V[0][6] ^^^ V[0][7]
    return (t0 ++ t1).cast (by omega)

/-- 8.3.1. -/
def Mac (D : Nat) [Degree D] (tag_len_bits : Nat) [TagLength tag_len_bits] (data : Bits)
    (key nonce : Vector Bool 128) (h : data.length ≤ 8 * A_MAX := by bound) : Vector Bool tag_len_bits := Id.run do
  let mut V := Init D key nonce
  let data_blocks := Split (ZeroPad data (R D)) (R D)
  for di in data_blocks.toList do
    V := Absorb V di
  return FinalizeMac V tag_len_bits data.length

end AEGIS_128X

namespace AEGIS_256X
variable {D : Nat} [deg : Degree D]

/-- 8.4.2: the steps up to the end of the loops that give `tags`. -/
def finalizeLanes (V : State D) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (data_len_bits : Nat)
    (h : data_len_bits < 2 ^ 64 := by bound) : State D × Bits := Id.run do
  have := len.mem
  let u := LE64 data_len_bits ++ LE64 tag_len_bits
  let t := concat fun i : Fin D => V[i][3] ^^^ u
  let V := Repeat 7 (Update · t) V
  let mut tags := []
  if tag_len_bits = 128 then
    for ⟨i, _⟩ in between 1 (D - 1) do
      let ti := V[i][0] ^^^ V[i][1] ^^^ V[i][2] ^^^ V[i][3] ^^^ V[i][4] ^^^ V[i][5]
      tags := tags ++ ti.toList
  else
    for ⟨i, _⟩ in between 1 (D - 1) do
      let ti0 := V[i][0] ^^^ V[i][1] ^^^ V[i][2]
      let ti1 := V[i][3] ^^^ V[i][4] ^^^ V[i][5]
      tags := tags ++ (ti0 ++ ti1).toList
  return (V, tags)

/-- 8.4.2. -/
def FinalizeMac (V : State D) (tag_len_bits : Nat) [len : TagLength tag_len_bits] (data_len_bits : Nat)
    (h : data_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits := Id.run do
  have := len.mem
  have := deg.bounds
  let mut (V, tags) := finalizeLanes V tag_len_bits data_len_bits
  if D > 1 then
    for v in (Split tags 128).toList do
      V := Absorb V (ZeroPadBlock v (R D))
    let u := LE64 D ++ LE64 tag_len_bits
    let t := ZeroPadBlock (V[0][3] ^^^ u).toList (R D)
    V := Repeat 7 (Update · t) V
  if _ : tag_len_bits = 128 then
    return (V[0][0] ^^^ V[0][1] ^^^ V[0][2] ^^^ V[0][3] ^^^ V[0][4] ^^^ V[0][5]).cast (by omega)
  else
    let t0 := V[0][0] ^^^ V[0][1] ^^^ V[0][2]
    let t1 := V[0][3] ^^^ V[0][4] ^^^ V[0][5]
    return (t0 ++ t1).cast (by omega)

/-- 8.4.1. -/
def Mac (D : Nat) [Degree D] (tag_len_bits : Nat) [TagLength tag_len_bits] (data : Bits)
    (key nonce : Vector Bool 256) (h : data.length ≤ 8 * A_MAX := by bound) : Vector Bool tag_len_bits := Id.run do
  let mut V := Init D key nonce
  let data_blocks := Split (ZeroPad data (R D)) (R D)
  for di in data_blocks.toList do
    V := Absorb V di
  return FinalizeMac V tag_len_bits data.length

end AEGIS_256X

/-! ## 10 IANA considerations -/

/-- 10: a variant with `k` bytes of key and of nonce as an algorithm of RFC 5116, whose ciphertext is
`combined_ct`. -/
def aead (k tag_len_bits : Nat) [len : TagLength tag_len_bits] (Encrypt : Encryption (8 * k) tag_len_bits)
    (Decrypt : Decryption (8 * k) tag_len_bits) (h : 1 ≤ k ∧ k ≤ 255 := by decide) : Rfc5116.AEAD :=
  have := len.mem
  { K_LEN := k
    P_MAX := P_MAX
    A_MAX := A_MAX
    N_MIN := k
    N_MAX := k
    C_MAX := C_MAX tag_len_bits
    C_LEN p := p + tag_len_bits / 8
    encrypt K N P A _ :=
      let (ct, tag) := Encrypt (bitsOfBytesMsb P) (bitsOfBytesMsb A) (bits K) (bits (first k N))
        (by simp [Lengths] at *; omega)
      bytesOfBitsMsb ((combined_ct ct tag).cast (by bound))
    decrypt K N A C _ :=
      if _ : C.length < tag_len_bits / 8 then none else do
        let p := C.length - tag_len_bits / 8
        let ct := Truncate (bitsOfBytesMsb C) (8 * p)
        let tag := Tail (bitsOfBytesMsb C) tag_len_bits
        let msg ← Decrypt ct tag (bitsOfBytesMsb A) (bits K) (bits (first k N))
          (by simp [Lengths, C_MAX, p] at *; omega)
        return bytesOfBitsMsb (n := p) (msg.cast (by bound))
    sizes := by bound
    le_C_MAX := by bound
    eq_C_MAX := ⟨_, Nat.le_refl _, rfl⟩ }

/-- Table 2. An identifier does not fix the length of the tag. -/
def registry (tag_len_bits : Nat) [TagLength tag_len_bits] : Nat → Option Rfc5116.AEAD
  | 32 => aead 16 tag_len_bits (@AEGIS_128L.Encrypt _ _) (@AEGIS_128L.Decrypt _ _)
  | 33 => aead 32 tag_len_bits (@AEGIS_256.Encrypt _ _) (@AEGIS_256.Decrypt _ _)
  | 34 => aead 16 tag_len_bits (@AEGIS_128X2.Encrypt _ _ _) (@AEGIS_128X2.Decrypt _ _ _)
  | 35 => aead 16 tag_len_bits (@AEGIS_128X4.Encrypt _ _ _) (@AEGIS_128X4.Decrypt _ _ _)
  | 36 => aead 32 tag_len_bits (@AEGIS_256X2.Encrypt _ _ _) (@AEGIS_256X2.Decrypt _ _ _)
  | 37 => aead 32 tag_len_bits (@AEGIS_256X4.Encrypt _ _ _) (@AEGIS_256X4.Decrypt _ _ _)
  | _ => none

end Standards.Rfc10032Second
