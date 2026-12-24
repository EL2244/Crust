import Standards.Fips180.Fast

/-!
# RFC 8554, Leighton-Micali Hash-Based Signatures (April 2019), second text

In the notation of 3.1, `||` is `++`, `AND` is `&&&`, `>>` and `<<` are `>>>` and `<<<`, and `xor` is `^^^`. INVALID
and FAILURE are `none`, and a verification gives `true` for VALID and `false` for INVALID. A typecode that has been
looked up in its table is given as the row, an instance of `Params`.
-/
namespace Standards.Rfc8554Second

/-! ## 3 Notation -/

/-- 3.1. -/
def u8str (X : Nat) (h : X < 2 ^ 8 := by bound) : Vector Byte 1 := bytesBE (n := 1) (.ofNatLT X h)
def u16str (X : Nat) (h : X < 2 ^ 16 := by bound) : Vector Byte 2 := bytesBE (n := 2) (.ofNatLT X h)
def u32str (X : Nat) (h : X < 2 ^ 32 := by bound) : Vector Byte 4 := bytesBE (n := 4) (.ofNatLT X h)

/-- The bound that `strTou32` needs. -/
theorem natOfBytesLE_lt (X : Bytes) : natOfBytesLE X < 256 ^ X.length := by
  induction X with
  | nil => decide
  | cons b X ih => have := b.isLt; simp only [natOfBytesLE, List.foldr_cons, List.length_cons, Nat.pow_succ] at *; omega

/-- 3.1: a 32-bit unsigned integer. -/
abbrev U32 := Fin (2 ^ 32)

/-- 3.1. -/
def strTou32 (S : Vector Byte 4) : U32 := ⟨natOfBytesBE S, by simpa [natOfBytesBE] using natOfBytesLE_lt S.toList.reverse⟩

/-- 3.1.3. -/
def byte (S : Bytes) (i : Nat) (h : i < S.length := by bound) : Byte := S[i]

/-- 3.1.3: `bytes(S, i, j)`, of length `s`. -/
def bytes (S : Bytes) (i j : Nat) {s : Nat} (h : i + s = j + 1 ∧ j < S.length := by bound) : Vector Byte s :=
  first s (S.drop i)

/-- 3.1.3: the `i` and `w` for which `coef(S, i, w)` is defined. -/
abbrev IsCoef (S : Bytes) (i w : Nat) : Prop := w ∈ [1, 2, 4, 8] ∧ i * w < 8 * S.length

/-- 3.1.3. -/
def coef (S : Bytes) (i w : Nat) (h : IsCoef S i w := by bound) : Nat :=
  (2 ^ w - 1) &&& (byte S (i * w / 8) >>> (8 - (w * (i % (8 / w)) + w))).toNat

theorem coef_le {S i w} (h : IsCoef S i w) : coef S i w h ≤ 2 ^ w - 1 := Nat.and_le_left

/-! ## B LM-OTS parameter options, which 4.1 needs -/
namespace B
variable (n w : Nat) [NeZero w]

/-- B. -/
def u : Nat := ceilDiv (8 * n) w
def v : Nat := ceilDiv (((2 ^ w - 1) * u n w).log2 + 1) w
def ls : Int := 16 - v n w * w
def p : Nat := u n w + v n w

end B

/-! ## 4 LM-OTS one-time signatures -/
namespace LMOTS

/-- 4.1, with the typecode of 3.2. The bounds keep every input of `H` but the message within its limit, and every `i`
below the constants of 7.1, as 9.1 asks. -/
class Params where
  type : U32
  hash : Hash
  (n w p ls : Nat)
  [positive : NeZero w]
  range : hash.L = n ∧ 2 ^ 31 ≤ hash.max ∧ w ∈ [1, 2, 4, 8] ∧ p = B.p n w ∧ ls = B.ls n w ∧ p ≤ 2 ^ 15 := by decide

export Params (type n w p ls)

/-- Table 1, with the typecodes of Table 4. -/
abbrev LMOTS_SHA256_N32_W1 : Params := { type := 1, hash := Fips180.SHA256.bytes, n := 32, w := 1, p := 265, ls := 7 }
abbrev LMOTS_SHA256_N32_W2 : Params := { type := 2, hash := Fips180.SHA256.bytes, n := 32, w := 2, p := 133, ls := 6 }
abbrev LMOTS_SHA256_N32_W4 : Params := { type := 3, hash := Fips180.SHA256.bytes, n := 32, w := 4, p := 67, ls := 4 }
abbrev LMOTS_SHA256_N32_W8 : Params := { type := 4, hash := Fips180.SHA256.bytes, n := 32, w := 8, p := 34, ls := 0 }

def Table1 : List Params := [LMOTS_SHA256_N32_W1, LMOTS_SHA256_N32_W2, LMOTS_SHA256_N32_W4, LMOTS_SHA256_N32_W8]

section
variable [P : Params]

/-- 4.1. -/
def H (M : Bytes) (h : M.length < P.hash.max := by bound) : Vector Byte n := (P.hash M h).cast P.range.1

/-- Table 1: the last column. -/
abbrev sig_len : Nat := 4 + n * (p + 1)

/-- What the indices and lengths below need of the ranges. -/
theorem sizes : n ≤ 2 ^ 15 ∧ 2 ^ 31 ≤ P.hash.max ∧ p ≤ 2 ^ 15 ∧ p * n ≤ 2 ^ 30 ∧ 2 ≤ 2 ^ w ∧ 2 ^ w ≤ 256 ∧
    p * w ≤ 8 * n + 16 := by
  obtain ⟨-, hH, hw, hp, hl, hb⟩ := P.range
  simp only [B.p, B.ls, B.u, ceilDiv] at hp hl
  have hn : n ≤ 2 ^ 15 := by grind
  have := Nat.mul_le_mul hb hn
  grind

theorem isCoef_hash (S : Vector Byte n) (i : Fin (n * 8 / w)) : IsCoef S i w :=
  ⟨P.range.2.2.1, by
    have := (Nat.le_div_iff_mul_le (by have := P.range; grind)).1 i.isLt
    have := P.positive.out; simp [Nat.succ_mul] at *; omega⟩

theorem isCoef_chain (S : Vector Byte n) (c : Vector Byte 2) (i : Fin p) : IsCoef (S.toList ++ c.toList) i w :=
  ⟨P.range.2.2.1, by
    have := Nat.mul_le_mul_right w i.isLt
    have := sizes; have := P.positive.out; simp [Nat.succ_mul] at *; omega⟩

/-- 4.2. The typecode is that of the instance of `Params`. -/
structure PrivateKey where
  I : Vector Byte 16
  q : U32
  x : Vector (Vector Byte n) p

/-- Algorithm 0, steps 1 to 4. -/
def privateKey (I : Vector Byte 16) (q : U32) (random : Fin p → RBG n) : Option PrivateKey := do
  -- 1., 2., 3., 4.
  let x ← Vector.ofFnM random
  return { I, q, x }

/-- Algorithm 0, step 5. -/
def PrivateKey.string (key : PrivateKey) : Vector Byte (24 + p * n) :=
  -- 5.
  u32str type ++ key.I ++ u32str key.q ++ key.x.flatten

/-- 4.3. -/
abbrev D_PBLC : Nat := 0x8080

/-- Algorithm 1, steps 1 to 4. -/
def K (key : PrivateKey) : Vector Byte n :=
  have := sizes
  -- 1., 2., 3.
  let { I, q, x } := key
  -- 4.
  let y : Vector (Vector Byte n) p := .ofFn fun i => Id.run do
    let mut tmp := x[i]
    for j in List.finRange (2 ^ w - 1) do
      tmp := H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)
    return tmp
  H (I ++ u32str q ++ u16str D_PBLC ++ y.flatten)

/-- Algorithm 1, step 5. -/
def publicKey (key : PrivateKey) : Vector Byte (24 + n) :=
  -- 5.
  u32str type ++ key.I ++ u32str key.q ++ K key

/-- Algorithm 2. -/
def Cksm (S : Vector Byte n) : BitVec 16 := Id.run do
  let mut sum : BitVec 16 := 0
  for i in List.finRange (n * 8 / w) do
    sum := sum + (2 ^ w - 1) - .ofNat 16 (coef S i w (isCoef_hash S i))
  return sum <<< ls

/-- 4.5. -/
abbrev D_MESG : Nat := 0x8181

/-- 4.5: the messages short enough for `H`. -/
abbrev Fits (message : Bytes) : Prop := 22 + n + message.length < P.hash.max

/-- Algorithm 3. -/
def sign (key : PrivateKey) (message : Bytes) (C : RBG n) : Option (Vector Byte sig_len) := do
  have := sizes
  if hm : ¬ Fits message then none else
  -- 1., 2., 3.
  let { I, q, x } := key
  -- 4.
  let C ← C
  -- 5.
  let Q := H (I ++ u32str q ++ u16str D_MESG ++ C ++ message)
  let y : Vector (Vector Byte n) p := .ofFn fun i => Id.run do
    let a := coef (Q ++ u16str (Cksm Q).toNat) i w (isCoef_chain ..)
    have : a ≤ 2 ^ w - 1 := coef_le _
    let mut tmp := x[i]
    for j in List.finRange a do
      tmp := H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)
    return tmp
  -- 6.
  return (u32str type ++ C ++ y.flatten).cast (by grind)

/-- Algorithm 4b. `pubtype` is `type`. -/
def candidate (signature message : Bytes) (I : Vector Byte 16) (q : U32) : Option (Vector Byte n) := do
  have := sizes
  if hm : ¬ Fits message then none else
  -- 1.
  if h1 : signature.length < 4 then none else
  -- 2a.
  let sigtype := strTou32 (bytes signature 0 3)
  -- 2b.
  if sigtype ≠ type then none else
  -- 2c.
  if h2 : signature.length ≠ 4 + n * (p + 1) then none else
  -- 2d.
  let C : Vector Byte n := bytes signature 4 (3 + n) (by simp [Nat.mul_add] at h2; omega)
  -- 2e.
  let y : Vector (Vector Byte n) p := .ofFn fun i => bytes signature (4 + n * (i + 1)) (3 + n * (i + 2)) (by
    have := Nat.mul_le_mul_left n i.isLt; simp only [Nat.mul_succ] at this h2 ⊢; omega)
  -- 3.
  let Q := H (I ++ u32str q ++ u16str D_MESG ++ C ++ message)
  let z : Vector (Vector Byte n) p := .ofFn fun i => Id.run do
    let a := coef (Q ++ u16str (Cksm Q).toNat) i w (isCoef_chain ..)
    let mut tmp := y[i]
    for j in between a (2 ^ w - 2) do
      tmp := H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)
    return tmp
  let Kc := H (I ++ u32str q ++ u16str D_PBLC ++ z.flatten)
  -- 4.
  return Kc

end

/-- 3.2: the row with this typecode. -/
def lookup (table : List Params) (t : U32) : Option Params := table.find? (·.type = t)

/-- Algorithm 4a, for a table such as Table 1. -/
def verify (table : List Params) (publicKey message signature : Bytes) : Bool := Option.isSome do
  -- 1.
  if h1 : publicKey.length < 4 then none else
  -- 2a.
  let pubtype := strTou32 (bytes publicKey 0 3)
  -- 2b.
  let P ← lookup table pubtype
  if h2 : publicKey.length ≠ 24 + n then none else
  -- 2c.
  let I := bytes publicKey 4 19
  -- 2d.
  let q := strTou32 (bytes publicKey 20 23)
  -- 2e.
  let K : Vector Byte n := bytes publicKey 24 (23 + n)
  -- 3.
  let Kc ← candidate signature message I q
  -- 4.
  guard (Kc = K)

end LMOTS

/-! ## 5 Leighton-Micali signatures -/
namespace LMS
open LMOTS (n p)

/-- 5.1, with the typecode of 3.2. The ranges keep every input of `H` within its limit and every node number
within 32 bits. -/
class Params where
  type : U32
  hash : Hash
  (m h : Nat)
  range : hash.L = m ∧ m ≤ 2 ^ 15 ∧ 2 ^ 31 ≤ hash.max ∧ h ≤ 31 := by decide

export Params (type m h)

/-- Table 2, with the typecodes of Table 5. -/
abbrev LMS_SHA256_M32_H5 : Params := { type := 5, hash := Fips180.SHA256.bytes, m := 32, h := 5 }
abbrev LMS_SHA256_M32_H10 : Params := { type := 6, hash := Fips180.SHA256.bytes, m := 32, h := 10 }
abbrev LMS_SHA256_M32_H15 : Params := { type := 7, hash := Fips180.SHA256.bytes, m := 32, h := 15 }
abbrev LMS_SHA256_M32_H20 : Params := { type := 8, hash := Fips180.SHA256.bytes, m := 32, h := 20 }
abbrev LMS_SHA256_M32_H25 : Params := { type := 9, hash := Fips180.SHA256.bytes, m := 32, h := 25 }

def Table2 : List Params :=
  [LMS_SHA256_M32_H5, LMS_SHA256_M32_H10, LMS_SHA256_M32_H15, LMS_SHA256_M32_H20, LMS_SHA256_M32_H25]

section
variable [P : Params]

/-- 5.1. -/
def H (M : Bytes) (hM : M.length < P.hash.max := by bound) : Vector Byte m := (P.hash M hM).cast P.range.1

/-- What the indices and lengths below need of the ranges. -/
theorem sizes : m ≤ 2 ^ 15 ∧ 2 ^ 31 ≤ P.hash.max ∧ 2 ^ (h + 1) = 2 * 2 ^ h ∧ 0 < 2 ^ h ∧ 2 ^ h ≤ 2 ^ 31 :=
  ⟨P.range.2.1, P.range.2.2.1, by omega, Nat.two_pow_pos _, Nat.pow_le_pow_right (by omega) P.range.2.2.2⟩

variable [O : LMOTS.Params]

/-- 5.2. The key is exhausted when `q = 2^h`. -/
structure PrivateKey where
  I : Vector Byte 16
  OTS_PRIV : Vector LMOTS.PrivateKey (2 ^ h)
  q : Fin (2 ^ h + 1)

/-- Algorithm 5. `random q` are the draws of Algorithm 0 for leaf `q`. -/
def privateKey (I : RBG 16) (random : Fin (2 ^ h) → Fin p → RBG n) : Option PrivateKey := do
  have := sizes
  -- 1., 2.
  let I ← I
  -- 3.
  let OTS_PRIV ← Vector.ofFnM fun q => LMOTS.privateKey I ⟨q, by omega⟩ (random q)
  -- 4.
  return { I, OTS_PRIV, q := 0 }

/-- 5.3. -/
def OTS_PUB_HASH (key : PrivateKey) : Vector (Vector Byte n) (2 ^ h) := key.OTS_PRIV.map LMOTS.K

abbrev D_LEAF : Nat := 0x8282
abbrev D_INTR : Nat := 0x8383

/-- 5.3: `T[r]`. The recursion ends because `r` grows. -/
def T (I : Vector Byte 16) (OTS_PUB_HASH : Vector (Vector Byte n) (2 ^ h)) (r : Nat)
    (hr : 1 ≤ r ∧ r < 2 ^ (h + 1) := by bound) : Vector Byte m :=
  have := sizes; have := LMOTS.sizes
  if hl : r ≥ 2 ^ h then H (I ++ u32str r ++ u16str D_LEAF ++ OTS_PUB_HASH[r - 2 ^ h])
  else H (I ++ u32str r ++ u16str D_INTR ++ T I OTS_PUB_HASH (2 * r) ++ T I OTS_PUB_HASH (2 * r + 1))
termination_by 2 ^ (h + 1) - r

/-- 5.3. -/
def publicKey (key : PrivateKey) : Vector Byte (24 + m) :=
  have := sizes
  u32str type ++ u32str O.type ++ key.I ++ T key.I (OTS_PUB_HASH key) 1

/-- 5.4: the length of a signature. -/
abbrev sig_len : Nat := 12 + n * (p + 1) + m * h

omit O in
/-- The node that step 4 of Appendix D reads is in the tree. -/
theorem sibling {r i : Nat} (hr : 2 ^ h ≤ r ∧ r < 2 ^ (h + 1)) (hi : i < h) :
    1 ≤ (r / 2 ^ i) ^^^ 1 ∧ (r / 2 ^ i) ^^^ 1 < 2 ^ (h + 1) := by
  have := sizes
  have : 2 * 2 ^ i ≤ 2 ^ h := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by omega) hi
  have : 2 ≤ r / 2 ^ i := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).2 (by omega)
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hr.2) (by omega)⟩
  have := congrArg (· ^^^ 1) e; simp [Nat.xor_assoc] at this; omega

/-- D, and 5.4.1: the signature and the next value of the key. An exhausted key does not sign. -/
def sign (key : PrivateKey) (message : Bytes) (C : RBG n) : Option (Vector Byte sig_len × PrivateKey) := do
  have := sizes
  let q := key.q.val
  if hq : q = 2 ^ h then none else
  -- 1., 2., 3.
  let ots_signature ← LMOTS.sign key.OTS_PRIV[q] message C
  -- 4.
  let OTS_PUB_HASH := OTS_PUB_HASH key
  let r := 2 ^ h + q
  let path : Vector (Vector Byte m) h := .ofFn fun i =>
    let temp := (r / 2 ^ i.val) ^^^ 1
    T key.I OTS_PUB_HASH temp (sibling (by omega) i.isLt)
  -- 5.
  let S := u32str q ++ ots_signature ++ u32str type ++ path.flatten
  -- 6.
  let key := { key with q := ⟨q + 1, by omega⟩ }
  -- 7.
  return (S.cast (by grind), key)

end

section
variable [P : Params]

/-- Algorithm 6a, the loop of step 4. It ends because `node_num` falls. -/
def candidate.while (I : Vector Byte 16) (path : Vector (Vector Byte m) h) (node_num : Nat) (tmp : Vector Byte m)
    (i : Nat) (hi : node_num * 2 ^ i < 2 ^ (h + 1)) : Vector Byte m :=
  if hn : node_num > 1 then
    have := sizes; have := Nat.mul_le_mul_right (2 ^ i) (Nat.div_mul_le_self node_num 2)
    have : node_num < 2 ^ (h + 1) := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)) hi
    have : i < h := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by
      have := Nat.mul_le_mul_right (2 ^ i) hn; omega)
    let tmp :=
      if node_num % 2 = 1 then H (I ++ u32str (node_num / 2) ++ u16str D_INTR ++ path[i] ++ tmp)
      else H (I ++ u32str (node_num / 2) ++ u16str D_INTR ++ tmp ++ path[i])
    candidate.while I path (node_num / 2) tmp (i + 1) (by rw [Nat.pow_succ', ← Nat.mul_assoc]; omega)
  else tmp
termination_by node_num
decreasing_by omega

/-- Algorithm 6a. `pubtype` is `type`. -/
def candidate (table1 : List LMOTS.Params) (signature message : Bytes) (I : Vector Byte 16) (ots_typecode : U32) :
    Option (Vector Byte m) := do
  have := sizes
  -- 1.
  if h1 : signature.length < 8 then none else
  -- 2a.
  let q := strTou32 (bytes signature 0 3)
  -- 2b.
  let otssigtype := strTou32 (bytes signature 4 7)
  -- 2c.
  if otssigtype ≠ ots_typecode then none else
  -- 2d.
  let O ← LMOTS.lookup table1 otssigtype
  have := LMOTS.sizes
  if h2 : signature.length < 12 + n * (p + 1) then none else
  -- 2e.
  let lmots_signature : Vector Byte LMOTS.sig_len := bytes signature 4 (7 + n * (p + 1))
  -- 2f.
  let sigtype := strTou32 (bytes signature (8 + n * (p + 1)) (11 + n * (p + 1)))
  -- 2g.
  if sigtype ≠ type then none else
  -- 2h., 2i.
  if h3 : q.val ≥ 2 ^ h ∨ signature.length ≠ 12 + n * (p + 1) + m * h then none else
  -- 2j.
  let path : Vector (Vector Byte m) h := .ofFn fun i =>
    bytes signature (12 + n * (p + 1) + m * i) (11 + n * (p + 1) + m * (i + 1)) (by
      have := Nat.mul_le_mul_left m i.isLt; simp only [Nat.mul_succ m] at this ⊢; omega)
  -- 3.
  let Kc ← LMOTS.candidate lmots_signature message I q
  -- 4.
  let node_num := 2 ^ h + q.val
  let tmp := H (I ++ u32str node_num ++ u16str D_LEAF ++ Kc)
  let Tc := candidate.while I path node_num tmp 0 (by omega)
  -- 5.
  return Tc

end

/-- 3.2: the row with this typecode. -/
def lookup (table : List Params) (t : U32) : Option Params := table.find? (·.type = t)

/-- Algorithm 6, for tables such as Tables 1 and 2. -/
def verify (table1 : List LMOTS.Params) (table2 : List Params) (publicKey message signature : Bytes) : Bool :=
  Option.isSome do
  -- 1.
  if h1 : publicKey.length < 8 then none else
  -- 2a.
  let pubtype := strTou32 (bytes publicKey 0 3)
  -- 2b.
  let ots_typecode := strTou32 (bytes publicKey 4 7)
  -- 2c.
  let P ← lookup table2 pubtype
  -- 2d.
  if h2 : publicKey.length ≠ 24 + m then none else
  -- 2e.
  let I := bytes publicKey 8 23
  -- 2f.
  let T₁ : Vector Byte m := bytes publicKey 24 (23 + m)
  -- 3.
  let Tc ← candidate table1 signature message I ots_typecode
  -- 4.
  guard (Tc = T₁)

end LMS

/-! ## 6 Hierarchical signatures -/
namespace HSS

/-- 6: the numbers of levels. -/
class Levels (L : Nat) : Prop where
  range : 1 ≤ L ∧ L ≤ 8

/-- 6: the parameter sets of a level. -/
structure Params where
  ots : LMOTS.Params
  lms : LMS.Params

/-- 6: an LMS private key of any level, with its parameter sets. -/
structure Prv extends Params where
  key : @LMS.PrivateKey lms ots

/-- 6: a key is exhausted when it has signed `2^h` messages. -/
abbrev Prv.Exhausted (prv : Prv) : Prop := (@LMS.PrivateKey.q prv.lms prv.ots prv.key).val = 2 ^ prv.lms.h

/-- 6: a draw of as many bytes as the parameter sets of the level ask for. -/
abbrev Draw := (k : Nat) → RBG k

/-- 6: the draws of Algorithm 5, `I` and then `x[i]` for each leaf `q`. -/
structure KeyDraws where
  I : RBG 16
  x : (q i : Nat) → Draw

/-- 6: an LMS key pair by 5.2 and 5.3, the private key first. -/
def lms_key_pair (P : Params) (random : KeyDraws) : Option (Prv × Bytes) := do
  let { ots, lms } := P
  let key ← LMS.privateKey random.I fun q i => random.x q i _
  return ({ ots, lms, key }, LMS.publicKey key)

/-- 6: `lms_signature(msg, prv)`, and the next value of `prv`. -/
def lms_signature (msg : Bytes) (prv : Prv) (C : Draw) : Option (Bytes × Prv) := do
  let { ots, lms, key } := prv
  let (S, key) ← LMS.sign key msg (C _)
  return (S, { ots, lms, key })

/-- 6.1. -/
structure PrivateKey (L : Nat) where
  prv : Vector Prv L
  pub : Vector Bytes L
  sig : Vector Bytes (L - 1)

variable {L : Nat} [Levels L]

/-- Algorithm 7. `random i` are the draws for the key pair of level `i`, and `C i` is the randomizer of `sig[i]`. -/
def keyPair (P : Vector Params L) (random : Fin L → KeyDraws) (C : Fin (L - 1) → Draw) :
    Option (Bytes × PrivateKey L) := do
  have := Levels.range (L := L)
  -- 1.
  let (priv₀, pub₀) ← lms_key_pair P[0] (random ⟨0, by omega⟩)
  let mut priv := Vector.replicate L priv₀
  let mut pub := Vector.replicate L pub₀
  let mut sig := Vector.replicate (L - 1) []
  -- 2.
  for ⟨i, hi⟩ in between 1 (L - 1) do
    let (privᵢ, pubᵢ) ← lms_key_pair P[i] (random ⟨i, by omega⟩)
    priv := priv.set i privᵢ
    pub := pub.set i pubᵢ
    let (S, next) ← lms_signature pub[i] priv[i - 1] (C ⟨i - 1, by omega⟩)
    sig := sig.set (i - 1) S
    priv := priv.set (i - 1) next
  -- 3.
  return (u32str L ++ pub[0], { prv := priv, pub, sig })

omit [Levels L] in
/-- Algorithm 8, the first loop of step 1. It ends because `d` falls. -/
def sign.while (prv : Vector Prv L) (d : Nat) (hd : 1 ≤ d ∧ d ≤ L) : Option { d : Nat // 1 ≤ d } :=
  if prv[d - 1].Exhausted then
    let d' := d - 1
    if h0 : d' = 0 then none else sign.while prv d' (by omega)
  else some ⟨d, hd.1⟩
termination_by d
decreasing_by omega

/-- Algorithm 8: the signature and the next value of the key. `random` and `C` are as in Algorithm 7. A new key
pair has the parameter sets of the one that it replaces. -/
def sign (key : PrivateKey L) (msg : Bytes) (random : Fin L → KeyDraws) (C : Fin L → Draw) :
    Option (Bytes × PrivateKey L) := do
  have := Levels.range (L := L)
  let mut { prv, pub, sig } := key
  -- 1.
  let ⟨d₀, _⟩ ← sign.while prv L (by omega)
  for ⟨d, hd⟩ in between d₀ (L - 1) do
    let (prv_d, pub_d) ← lms_key_pair prv[d].toParams (random ⟨d, by omega⟩)
    prv := prv.set d prv_d
    pub := pub.set d pub_d
    let (S, next) ← lms_signature pub[d] prv[d - 1] (C ⟨d - 1, by omega⟩)
    sig := sig.set (d - 1) S
    prv := prv.set (d - 1) next
  -- 2.
  let (sig_last, next) ← lms_signature msg prv[L - 1] (C ⟨L - 1, by omega⟩)
  prv := prv.set (L - 1) next
  -- 3.
  let signed_pub_key : Vector Bytes (L - 1) := .ofFn fun i => sig[i] ++ pub[i.val + 1]
  -- 4.
  return (u32str (L - 1) ++ signed_pub_key.toList.flatten ++ sig_last, { prv, pub, sig })

/-- 2: the signing algorithm. The next value of the key is `none` once every level is exhausted. -/
def interface (key : PrivateKey L) (msg : Bytes) (random : Fin L → KeyDraws) (C : Fin L → Draw) :
    Option (Bytes × Option (PrivateKey L)) := do
  let (S, next) ← sign key msg random C
  return (S, if ∀ prv ∈ next.prv, prv.Exhausted then none else some next)

/-- 6.3: a parsing routine takes an object from the front of a string, and leaves the rest. -/
abbrev Parser := StateT Bytes Option

/-- 3.3: the next `k` bytes. -/
def next (k : Nat) : Parser (Vector Byte k) := fun S =>
  if h : k ≤ S.length then some (first k S, S.drop k) else none

section
variable (table1 : List LMOTS.Params) (table2 : List LMS.Params)

/-- 3.3. Each routine gives the bytes of the object. -/
def XDR.lmots_signature : Parser Bytes := do
  let type ← next 4
  let O ← LMOTS.lookup table1 (strTou32 type)
  let C ← next O.n
  let y ← next (O.n * O.p)
  return type ++ C ++ y

def XDR.lms_path : Parser Bytes := do
  let type ← next 4
  let P ← LMS.lookup table2 (strTou32 type)
  let path ← next (P.m * P.h)
  return type ++ path

def XDR.lms_signature : Parser Bytes := do
  let q ← next 4
  let lmots_sig ← lmots_signature table1
  let nodes ← lms_path table2
  return q ++ lmots_sig ++ nodes

def XDR.lms_public_key : Parser Bytes := do
  let type ← next 4
  let P ← LMS.lookup table2 (strTou32 type)
  let ots_alg_type ← next 4
  let I ← next 16
  let K ← next P.m
  return type ++ ots_alg_type ++ I ++ K

def XDR.signed_public_key : Parser (Bytes × Bytes) := do
  let sig ← lms_signature table1 table2
  let pub ← lms_public_key table2
  return (sig, pub)

/-- 6.3, for tables such as Tables 1 and 2. -/
def verify (pub message S : Bytes) : Bool := Option.isSome do
  let lms_verify msg key sig := LMS.verify table1 table2 key msg sig
  let (L, pub) ← next 4 pub
  let L := (strTou32 L).val
  if L > 8 then none else
  let (Nspk, S) ← next 4 S
  let Nspk := (strTou32 Nspk).val
  if Nspk + 1 ≠ L then none else
  let (signed, S) ← (Vector.ofFnM fun _ : Fin Nspk => XDR.signed_public_key table1 table2) S
  let siglist := signed.map (·.1)
  let publist := signed.map (·.2)
  let (sig_last, S) ← XDR.lms_signature table1 table2 S
  if S ≠ [] then none else
  let mut key := pub
  for i in List.finRange Nspk do
    let sig := siglist[i]
    let msg := publist[i]
    if !lms_verify msg key sig then none
    key := msg
  guard (lms_verify message key sig_last)

end

/-- Table 3: the length of a signature, by the formats of 5.3, 5.4 and 6.2. -/
def SigSize (top : Params) (lower : List Params) : Nat :=
  4 + @LMS.sig_len top.lms top.ots + (lower.map fun P => 24 + P.lms.m + @LMS.sig_len P.lms P.ots).sum

end HSS

/-! ## A Pseudorandom key generation -/
namespace A
open LMOTS (n p H)
open LMS (m h)
variable [LMS.Params] [LMOTS.Params]

/-- A: `x_q[i]`. -/
def x (I : Vector Byte 16) (SEED : Vector Byte m) (q : Fin (2 ^ h)) (i : Fin p) : Vector Byte n :=
  have := LMS.sizes; have := LMOTS.sizes
  H (I ++ u32str q ++ u16str i ++ u8str 0xff ++ SEED)

/-- A: Algorithm 5 with these values in place of the draws of Algorithm 0. -/
def privateKey (I : RBG 16) (SEED : RBG m) : Option LMS.PrivateKey := do
  let SEED ← SEED
  let I ← I
  LMS.privateKey (some I) fun q i => some (x I SEED q i)

end A

/-! ## C An iterative algorithm for computing an LMS public key -/
namespace C
open LMOTS (n)
open LMS (m h H D_LEAF D_INTR)
variable [LMS.Params]

/-- C: the top of the stack and the rest, if it is not empty. -/
def pop {α : Type} : List α → Option (α × List α)
  | [] => none
  | top :: rest => some (top, rest)

/-- C: the inner loop. It ends because `j` falls. -/
def combine (I : Vector Byte 16) (r j : Nat) (temp : Vector Byte m) (stack : List (Vector Byte m))
    (hr : r < 2 ^ 32) : Option (Vector Byte m × List (Vector Byte m)) :=
  if hj : j % 2 = 1 then do
    have := LMS.sizes
    let r := (r - 1) / 2
    let j' := (j - 1) / 2
    let (left_side, stack) ← pop stack
    let temp := H (I ++ u32str r ++ u16str D_INTR ++ left_side ++ temp)
    combine I r j' temp stack (by omega)
  else some (temp, stack)
termination_by j
decreasing_by omega

/-- C: `T[1]`. -/
def public_key [LMOTS.Params] (I : Vector Byte 16) (OTS_PUB_HASH : Vector (Vector Byte n) (2 ^ h)) :
    Option (Vector Byte m) := do
  have := LMS.sizes; have := LMOTS.sizes
  let num_lmots_keys := 2 ^ h
  let mut stack := []
  for i in List.finRange (2 ^ h) do
    let r := i.val + num_lmots_keys
    let temp := H (I ++ u32str r ++ u16str D_LEAF ++ OTS_PUB_HASH[i])
    let j := i.val
    let (temp, rest) ← combine I r j temp stack (by omega)
    stack := temp :: rest
  let (public_key, _) ← pop stack
  return public_key

end C

end Standards.Rfc8554Second
