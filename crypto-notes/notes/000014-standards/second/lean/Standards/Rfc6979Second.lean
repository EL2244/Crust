import Standards.Curve
import Standards.Rfc2104
import Standards.Sp80090a

/-!
# RFC 6979, Deterministic Usage of DSA and ECDSA (August 2013), second text

With the verified erratum 3812. An integer modulo `q` is an element of `GF q`, and `H` is a `Hash`, so that
`hlen` is `8 * H.L`.
-/
namespace Standards.Rfc6979Second
open Rfc2104

/-! ## 2 DSA and ECDSA notations -/

/-- 2.1: the key parameters of DSA other than `q`. -/
structure DSA where
  p : Nat
  [nonzero : NeZero p]
  g : GF p

instance (D : DSA) : NeZero D.p := D.nonzero

/-- 2.1: the key parameters of ECDSA other than `q`. The curve is given by the multiplication of its points and
by the X coordinate as an integer, which the point at infinity does not have. -/
structure ECDSA (Point : Type) where
  mul : Nat → Point → Point
  X : Point → Option Nat
  G : Point

variable (q : Nat) [NeZero q] {Point : Type}

/-- 2.2. -/
def DSA.publicKey (D : DSA) (x : GF q) : GF D.p := D.g ^ x.val
def ECDSA.publicKey (E : ECDSA Point) (x : GF q) : Point := E.mul x.val E.G

/-- 2.3. -/
def qlen : Nat := q.log2 + 1
abbrev rlen : Nat := 8 * ceilDiv (qlen q) 8

omit [NeZero q] in
/-- The bound that `int2octets` needs. -/
theorem le_rlen : q ≤ 2 ^ rlen q :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by have := le_ceilDiv_mul (qlen q) 8; simp only [qlen, rlen] at *; omega))

/-- 2.3.2. -/
def bits2int (b : Bits) : Nat :=
  let blen := b.length
  -- 1.
  let b : Bits := if h : qlen q < blen then first (qlen q) b else zeros (qlen q - blen) ++ b
  -- 2.
  natOfBitsMsb b

/-- 2.3.2: the other description. -/
def bits2int' (b : Bits) : Nat :=
  let blen := b.length
  if blen > qlen q then natOfBitsMsb b / 2 ^ (blen - qlen q) else natOfBitsMsb b

/-- 2.3.3. -/
def int2octets (x : GF q) : Vector Byte (ceilDiv (qlen q) 8) :=
  bytesBE (.ofNatLT x.val (Nat.lt_of_lt_of_le (Fin.isLt x) (le_rlen q)))

/-- 2.3.4. -/
def bits2octets (b : Bits) : Vector Byte (ceilDiv (qlen q) 8) :=
  -- 1.
  let z1 := bits2int q b
  -- 2.
  let z2 := z1 mod q
  -- 3.
  int2octets q z2

/-- 2.4: step 3 before the check for zero. -/
def DSA.r (D : DSA) (k : GF q) : Option (GF q) := some ((D.g ^ k.val).val mod q)
def ECDSA.r (E : ECDSA Point) (k : GF q) : Option (GF q) := (E.X (E.mul k.val E.G)).map fun X : Nat => X mod q

/-- 2.4, for the digest `h1` and one value of `k`. `none` asks for a new `k`. -/
def signWith (r : GF q → Option (GF q)) (x : GF q) (h1 : Bits) (k : GF q) : Option (GF q × GF q) := do
  -- 1.
  let h : GF q := bits2int q h1 mod q
  -- 2.
  if k = 0 then none
  -- 3.
  let r ← r k
  if r = 0 then none
  -- 4.
  let s := (h + x * r) / k
  if s = 0 then none
  return (r, s)

/-! ## 3 Deterministic DSA and ECDSA -/

variable (H : Hash)

/-- 3.2: inputs that `H` can take, where `n` bytes follow `V` in the longest input of HMAC. -/
abbrev Fits (n : Nat) : Prop := H.B + H.L + n < H.max

/-- 3.2: the loop of h.2, which gives `V` and `T`. It ends because `T` grows. -/
def fill (K V : Vector Byte H.L) (T : Bits) : Vector Byte H.L × Bits :=
  have := H.sizes
  if T.length < qlen q then
    let V := HMAC H K V
    fill K V (T ++ bitsOfBytesMsb V)
  else (V, T)
termination_by qlen q - T.length
decreasing_by simp; omega

/-- 3.2: step h. -/
def candidates (suitable : GF q → Bool) (K V : Vector Byte H.L) (h : Fits H 1) :
    IfEnds {k // suitable k} :=
  -- 1., 2.
  let (V, T) := fill q H K V []
  -- 3.
  let k := bits2int q T
  if hk : 1 ≤ k ∧ k < q ∧ suitable (.ofNat q k) then some ⟨.ofNat q k, hk.2.2⟩ else
    let K := HMAC H K (V.toList ++ [0x00])
    let V := HMAC H K V
    candidates suitable K V h
partial_fixpoint

/-- 3.2: steps b to h, where `data` follows the internal octet in d and f. -/
def generate (suitable : GF q → Bool) (data : Bytes) (_ : Fits H (1 + data.length) := by bound) :
    IfEnds {k // suitable k} :=
  -- b.
  let V : Vector Byte H.L := .replicate H.L 0x01
  -- c.
  let K : Vector Byte H.L := .replicate H.L 0x00
  -- d.
  let K := HMAC H K (V.toList ++ [0x00] ++ data)
  -- e.
  let V := HMAC H K V
  -- f.
  let K := HMAC H K (V.toList ++ [0x01] ++ data)
  -- g.
  let V := HMAC H K V
  -- h.
  candidates q H suitable K V (by omega)

/-- 3.4. -/
def suitable (r : GF q → Option (GF q)) (x : GF q) (h1 : Bits) (k : GF q) : Bool := (signWith q r x h1 k).isSome

/-- 3.2, with the additional data `k'` of 3.6, which is empty in deterministic (EC)DSA. -/
def generateK (r : GF q → Option (GF q)) (x : GF q) (m : Bytes) (k' : Bytes := [])
    (h : m.length < H.max ∧ Fits H (1 + rlen q / 4 + k'.length) := by bound) :
    IfEnds {k // suitable q r x (bitsOfBytesMsb (H m h.1)) k} :=
  -- a.
  let h1 := bitsOfBytesMsb (H m h.1)
  generate q H (suitable q r x h1) (int2octets q x ++ bits2octets q h1 ++ k')

/-- 3: the signature. -/
def sign (r : GF q → Option (GF q)) (x : GF q) (m : Bytes)
    (_ : m.length < H.max ∧ Fits H (1 + rlen q / 4) := by bound) : IfEnds (GF q × GF q) :=
  (generateK q H r x m).map fun k => (signWith q r x _ k.val).get k.property

namespace Alternate
open Sp80090a (ApprovedHash HMAC_DRBG.State HMAC_DRBG_Instantiate_algorithm HMAC_DRBG_Generate_algorithm)
variable (H : ApprovedHash)

/-- 3.3: the repeated requests. -/
def requests (suitable : GF q → Bool) (W : HMAC_DRBG.State H) : IfEnds {k // suitable k} :=
  have := H.sizes
  -- b.
  let (bits, W) := (HMAC_DRBG_Generate_algorithm H W.reseed_counter W (qlen q) []).get
    (by simp [HMAC_DRBG_Generate_algorithm])
  let k := bits2int q bits
  if hk : k ≠ 0 ∧ k < q ∧ suitable (.ofNat q k) then some ⟨.ofNat q k, hk.2.2⟩ else requests suitable W
partial_fixpoint

/-- 3.3, for the digest `h1`. -/
def generateK (r : GF q → Option (GF q)) (x : GF q) (h1 : Bits)
    (_ : 8 * H.B + H.outlen + 8 + 2 * rlen q < 2 ^ H.B := by bound) : IfEnds {k // suitable q r x h1 k} :=
  -- a.
  let personalization_string := []
  let entropy_input := bitsOfBytesMsb (int2octets q x)
  let nonce := bitsOfBytesMsb (bits2octets q h1)
  requests q H _ (HMAC_DRBG_Instantiate_algorithm H entropy_input nonce personalization_string
    (by simp +zetaDelta only [length_bitsOfBytesMsb, Vector.length_toList, List.length_nil, rlen] at *; omega))

end Alternate

end Standards.Rfc6979Second
