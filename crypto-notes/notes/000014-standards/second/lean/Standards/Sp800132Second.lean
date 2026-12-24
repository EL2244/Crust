import Standards.Fips198
import Standards.Rfc8018Second

/-!
# SP 800-132, Recommendation for Password-Based Key Derivation, Part 1 (December 2010), second text

The master key is given bit by bit. Bit `b` of `T_i` is the parity of the number of `U_j` whose bit `b` is set, and
`mk` is the beginning of the string of all blocks. The options of 5.4 are paths through Figure 3.
-/
namespace Standards.Sp800132Second
open Rfc8018Second (orbit)

variable {B L n m k : Nat}

/-! ## 3 Definitions, acronyms and symbols -/

/-- 3.1: a segment of `n` bits in keying material of `m` bits. -/
structure Segment (m n : Nat) where
  start : Nat
  within : start + n ≤ m

def Segment.of (s : Segment m n) (X : Vector Bool m) : Vector Bool n :=
  .ofFn fun a => X[s.start + a.val]'(by have := s.within; omega)

def Segment.Disjoint (s : Segment m n) (t : Segment m k) : Prop := s.start + n ≤ t.start ∨ t.start + k ≤ s.start

/-- 3.3: `Int(i)`. -/
def Int (i : BitVec 32) : Vector Bool 32 := .ofFn fun a => i[31 - a.val]

/-! ## 5 Password-based key derivation functions -/

/-- 5: a member of the family is given by the hash function in HMAC and by `C`. -/
structure Member (B L : Nat) where
  H : Fips198.HashFunction B L
  sizes : 0 < L ∧ L ≤ B ∧ 8 * L < 2 ^ B - 8 * B
  C : Nat

/-- 5: the texts that HMAC takes. -/
abbrev Text (B : Nat) := {X : Bits // X.length < 2 ^ B - 8 * B}

/-- 5: the input to an execution. The last two conditions are those of FIPS 198-1. -/
structure Input (B : Nat) where
  P : Bits
  S : Bits
  kLen : Nat
  enough : 112 ≤ kLen
  salted : 128 ≤ S.length
  key : P.length < 2 ^ B
  text : S.length + 32 < 2 ^ B - 8 * B

/-- 5.1: `rv` is the randomly generated portion of `S`. -/
def RandomPortion (rv S : Bits) : Prop := 128 ≤ rv.length ∧ rv <:+: S

/-- A.2.1, from `n` bytes of the random bit generator. -/
def salt (purpose : Bits) (rv : RBG n) (_h : 128 ≤ 8 * n := by bound) : Option Bits :=
  rv.map fun rv : Vector Byte n => purpose ++ bitsOfBytesMsb rv

namespace Member
variable (F : Member B L) (x : Input B)

/-- 5.3: `U ↦ HMAC(P, U)`. -/
def next (U : Text B) : Text B :=
  have := F.sizes
  ⟨Fips198.HMAC bitsMsb (@F.H) x.P U ⟨by omega, x.key⟩ ⟨U.2, by omega⟩, by bound⟩

/-- 5.3: `U_1, …, U_C` for the block `i`. -/
def U (i : BitVec 32) : List (Text B) :=
  (orbit (F.next x) ⟨x.S ++ Int i, by have := x.text; bound⟩ F.C).toList.tail

/-- 5.3: `T_i`. -/
def T (i : BitVec 32) : Vector Bool (8 * L) :=
  let U := (F.U x i).map (·.val.toArray)
  .ofFn fun b => U.countP (·[b.val]? = some 1) % 2 = 1

/-- 5.3, where `hLen` is `8 * L` and `none` is the error indicator. -/
def PBKDF : Option (Vector Bool x.kLen) :=
  have : NeZero (8 * L) := ⟨by have := F.sizes; omega⟩
  if h : x.kLen > (2 ^ 32 - 1) * (8 * L) then none
  else
    let len := ceilDiv x.kLen (8 * L)
    have : len ≤ 2 ^ 32 - 1 := ceilDiv_le (by omega)
    let T : Vector _ len := .ofFn fun i => F.T x (.ofNatLT (i.val + 1) (by omega))
    some (.ofFn fun a =>
      have := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ Nat.lt_of_lt_of_le a.isLt (le_ceilDiv_mul x.kLen (8 * L)))
      have := Nat.mod_lt a (Nat.pos_of_neZero (8 * L))
      T[a.val / (8 * L)][a.val % (8 * L)])

end Member

/-- 5.4: how, in Option 2, the key of `n` bits that protects the DPK comes from a master key of `m` bits. It is a
portion of the master key (2a), or a portion of what a KDF derives from a portion (2b). -/
inductive Path (m n : Nat)
  | direct (portion : Segment m n)
  | derived {a b : Nat} (input : Segment m a) (KDF : Vector Bool a → Option (Vector Bool b)) (portion : Segment b n)

def Path.key : Path m n → (mk : Vector Bool m) → Option (Vector Bool n)
  | direct portion, mk => some (portion.of mk)
  | derived input KDF portion, mk => portion.of <$> KDF (input.of mk)

/-- 5.4: a means to protect data under keys of `n` bits. `recover` gives `none` if authentication fails. -/
structure Protection (n : Nat) where
  protect : Vector Bool n → Bits → Option Bits
  recover : Vector Bool n → Bits → Option Bits

/-- 5.4: the options for a DPK of `n` bits. In Option 2 the protected DPK is stored. -/
inductive Arrangement (m n : Nat)
  | option1a (segment : Segment m n)
  | option1b (KDF : Vector Bool m → Option (Vector Bool n))
  | option2 {k : Nat} (path : Path m k) (means : Protection k) (stored : Bits)

def Arrangement.DPK : Arrangement m n → (mk : Vector Bool m) → Option (Vector Bool n)
  | option1a segment, mk => some (segment.of mk)
  | option1b KDF, mk => KDF mk
  | option2 path means stored, mk => do
    let X ← means.recover (← path.key mk) stored
    if h : X.length = n then some (first n X) else none

/-- 5.4: Option 2 for a DPK from the random bit generator. -/
def Arrangement.create (path : Path m k) (means : Protection k) (mk : Vector Bool m) (DPK : RBG n) :
    Option (Arrangement m (8 * n)) := do
  return option2 path means (← means.protect (← path.key mk) (bitsOfBytesMsb (← DPK)))

/-- 5.4: after a change of password, what the key from `old` protects is recovered and protected under the key from
`new`. That is the data in Option 1, where `key` is `Arrangement.DPK`, and the DPK in Option 2, where it is `Path.key`. -/
def reprotect (key : Vector Bool m → Option (Vector Bool k)) (means : Protection k) (old new : Vector Bool m)
    (stored : Bits) : Option Bits := do
  means.protect (← key new) (← means.recover (← key old) stored)

/-- 5.4: the check of a password by a prefix, where `part` is the decryption of the part that contains it. -/
def prefixFound (expected part : Bits) : Bool := expected <+: part

end Standards.Sp800132Second
