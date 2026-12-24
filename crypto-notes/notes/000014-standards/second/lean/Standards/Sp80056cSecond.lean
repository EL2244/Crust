import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Sp800108Second

/-!
# SP 800-56C Rev. 2, Key-Derivation Methods in Key-Establishment Schemes (August 2020), second text

Each choice that the text leaves to an implementation is a value of a type, and the tables are functions on these
types. An input that goes with some choices only has a type that depends on the choice.
-/
namespace Standards.Sp80056cSecond
open Fips180 Fips197 Fips202 Sp800108Second

/-! ## 2 Scope and purpose -/

/-- 2: `Z' = Z || T`. -/
def hybrid (Z T : Bytes) : Bytes := Z ++ T

/-! ## 3 Definitions, symbols and abbreviations -/

/-- 3.1: a byte string as a bit string. Place `j` holds the digit of `2 ^ (7 - j mod 8)` in byte `⌊j / 8⌋`. -/
def bits (X : Bytes) : Bits :=
  let X := first X.length X
  List.ofFn fun j : Fin (8 * X.size) => (X[j.val / 8]'(by have := j.isLt; bound)).toNat.testBit (7 - j.val % 8)

/-- 3.1: a salt. That it is not null is in 4.1 and 5.1. -/
abbrev Salt := {s : Bytes // s ≠ []}

def Salt.zero (n : Nat) (h : n ≠ 0 := by decide) : Salt := ⟨.replicate n 0, by simpa⟩

/-- 3.2: the hash functions. -/
inductive SHA
  | SHA1 | SHA224 | SHA256 | SHA512_224 | SHA512_256 | SHA384 | SHA512 | SHA3_224 | SHA3_256 | SHA3_384 | SHA3_512

/-- 3.2: the lengths of AES keys, in bytes. -/
inductive AES
  | AES128 | AES192 | AES256

abbrev AES.key : AES → Nat
  | AES128 => 16 | AES192 => 24 | AES256 => 32

/-- 3.2: `AES-N-CMAC(k, x)`. -/
def AES.CMAC (N : AES) : PRF 128 :=
  .cmac (w := 8 * N.key) fun k => onBits (n := 16) fun x => match N, bytesOfBitsMsb k with
    | AES128, k => AES_128 x k | AES192, k => AES_192 x k | AES256, k => AES_256 x k

/-- 3.2: why a method gives the error indicator of 4.1, 5.1 and 5.3. -/
inductive Error
  | empty | repetitions | input | domain | expansion (e : Sp800108Second.Error)
  deriving DecidableEq

/-! ## 4 One-step key derivation -/

/-- Table 1: the bytes of an input block, the bytes of the output, and the most bits of an input. -/
abbrev SHA.block : SHA → Nat
  | SHA1 | SHA224 | SHA256 => 64
  | SHA512_224 | SHA512_256 | SHA384 | SHA512 => 128
  | SHA3_224 => 144 | SHA3_256 => 136 | SHA3_384 => 104 | SHA3_512 => 72

abbrev SHA.output : SHA → Nat
  | SHA1 => 20
  | SHA224 | SHA512_224 | SHA3_224 => 28
  | SHA256 | SHA512_256 | SHA3_256 => 32
  | SHA384 | SHA3_384 => 48
  | SHA512 | SHA3_512 => 64

abbrev SHA.most : SHA → Option Nat
  | SHA1 | SHA224 | SHA256 => some (2 ^ 64 - 1)
  | SHA512_224 | SHA512_256 | SHA384 | SHA512 => some (2 ^ 128 - 1)
  | _ => none

/-- Table 2. -/
abbrev SHA.mostHMAC : SHA → Option Nat
  | SHA1 | SHA224 | SHA256 => some (2 ^ 64 - 513)
  | SHA512_224 | SHA512_256 | SHA384 | SHA512 => some (2 ^ 128 - 1025)
  | _ => none

/-- 3.2: `hash(x)`. -/
def SHA.hash : (f : SHA) → (x : Bits) → (∀ m ∈ f.most, x.length ≤ m) → Vector Bool (8 * f.output)
  | SHA1, x, h => Fips180.SHA1 x (by have := h _ rfl; omega)
  | SHA224, x, h => Fips180.SHA224 x (by have := h _ rfl; omega)
  | SHA256, x, h => Fips180.SHA256 x (by have := h _ rfl; omega)
  | SHA512_224, x, h => Fips180.SHA512_224 x (by have := h _ rfl; omega)
  | SHA512_256, x, h => Fips180.SHA512_256 x (by have := h _ rfl; omega)
  | SHA384, x, h => Fips180.SHA384 x (by have := h _ rfl; omega)
  | SHA512, x, h => Fips180.SHA512 x (by have := h _ rfl; omega)
  | SHA3_224, x, _ => turned Fips202.SHA3_224 x
  | SHA3_256, x, _ => turned Fips202.SHA3_256 x
  | SHA3_384, x, _ => turned Fips202.SHA3_384 x
  | SHA3_512, x, _ => turned Fips202.SHA3_512 x

/-- 3.2: `HMAC-hash(k, x)`. -/
def SHA.HMAC (f : SHA) : PRF (8 * f.output) :=
  .hmac (B := f.block) fun x h => f.hash x (by cases f <;> simp [block] at * <;> omega)

/-- Table 3: `H_outputBits` under Option 3. -/
inductive Choice
  | fixed (n : Nat) (h : n ∈ [160, 224, 256, 384, 512] := by decide)
  | L

/-- 4.1: `default_salt` in the absence of an alternative. -/
def SHA.defaultSalt (f : SHA) : Salt := .zero f.block (by cases f <;> decide)

def kmacSalt : Variant → Salt
  | .KMAC128 => .zero 164
  | .KMAC256 => .zero 132

/-- 4.1: the three options, with `default_salt` where there is one. -/
inductive Auxiliary
  | hash (f : SHA)
  | hmac (f : SHA) (default_salt : Salt := f.defaultSalt)
  | kmac (v : Variant) (c : Choice) (default_salt : Salt := kmacSalt v)

abbrev Auxiliary.H_outputBits (L : Nat) : Auxiliary → Nat
  | hash f | hmac f _ => 8 * f.output
  | kmac _ (.fixed n _) _ => n
  | kmac _ .L _ => L

/-- 4.1: the bound on `max_H_inputBits`. -/
def Auxiliary.most : Auxiliary → Option Nat
  | hash f => f.most
  | hmac f _ => f.mostHMAC
  | kmac .. => none

/-- 4.1: `{salt}`, and the value that `H` uses. -/
abbrev Auxiliary.Given : Auxiliary → Type
  | hash _ => Unit
  | _ => Option Bytes

def saltOr (default_salt : Salt) : Option Bytes → Bytes
  | none | some [] => default_salt
  | some salt => salt

/-- 4.1: `S`. -/
def S : Bits := [0, 1, 0, 0, 1, 0, 1, 1] ++ [0, 1, 0, 0, 0, 1, 0, 0] ++ [0, 1, 0, 0, 0, 1, 1, 0]

/-- 4.1: `H(x)`. -/
def Auxiliary.H (L : Nat) : (a : Auxiliary) → a.Given → Bits → Option (Vector Bool (a.H_outputBits L))
  | hash f, _, x => if h : _ then some (f.hash x h) else none
  | hmac f d, salt, x => f.HMAC (bits (saltOr d salt)) x
  | kmac v _ d, salt, x => v.KMAC (bits (saltOr d salt)) x _ S

/-- 4.1: the parameters of an implementation. -/
structure OneStep where
  aux : Auxiliary
  max_H_inputBits : Nat
  valid : 0 < max_H_inputBits ∧ ∀ m ∈ aux.most, max_H_inputBits ≤ m

instance (a : Auxiliary) (L : Nat) [NeZero L] : NeZero (a.H_outputBits L) := ⟨by
  match a with
  | .hash f | .hmac f _ => cases f <;> simp
  | .kmac _ (.fixed n h) _ => rintro (rfl : n = 0); simp at h
  | .kmac _ .L _ => exact NeZero.ne L⟩

/-- 4.1. -/
def OneStep.KDM (p : OneStep) (Z : Bytes) (salt : p.aux.Given) (L : Nat) (FixedInfo : Bits) :
    Except Error (Vector Bool L) :=
  -- 3., 6.1.
  let x (i : Nat) : Bits := (Binary.bigEndian 32).digits i ++ bits Z ++ FixedInfo
  -- 1.
  if h : L = 0 then throw .empty else
  have : NeZero L := ⟨h⟩
  -- 2.
  if ceilDiv L (p.aux.H_outputBits L) > 2 ^ 32 - 1 then throw .repetitions
  -- 4.
  else if (x 0).length > p.max_H_inputBits then throw .input
  -- 5., 6., 6.2., 6.3., 7., 8.
  else (leftmost L fun i _ => p.aux.H L salt (x i)).elim (throw .domain) pure

/-! ## 5 Two-step key derivation -/

/-- 5.1: the auxiliary MAC algorithm. -/
inductive Extractor
  | hmac (f : SHA)
  | cmac (N : AES)

/-- Table 4, and Table 5: the bit length of `K_DK`. -/
abbrev Extractor.length : Extractor → Nat
  | hmac f => 8 * f.output
  | cmac _ => 128

instance (e : Extractor) : NeZero e.length := ⟨by
  match e with
  | .hmac f => cases f <;> decide
  | .cmac _ => simp⟩

/-- 5.1: the MAC of the first step, the PRF of the second, and the salt in the absence of an alternative. -/
def Extractor.MAC : (e : Extractor) → PRF e.length
  | hmac f => f.HMAC
  | cmac N => N.CMAC

def Extractor.PRF : (e : Extractor) → PRF e.length
  | hmac f => f.HMAC
  | cmac _ => AES.AES128.CMAC

def Extractor.defaultSalt : Extractor → Salt
  | hmac f => f.defaultSalt
  | cmac N => .zero N.key (by cases N <;> decide)

/-- 5.1: the parameters of an implementation, and what one expansion takes from `OtherInput`. -/
structure TwoStep where
  mac : Extractor
  mode : Mode
  format : Format

structure Request (m : Mode) where
  L : Nat
  positive : 0 < L
  IV : m.IV
  Label : Bits
  Context : Bits

/-- Figure 1: the two boxes. -/
def TwoStep.extract (p : TwoStep) (Z : Bytes) (salt : Salt) : Except Error (Vector Bool p.mac.length) :=
  (p.mac.MAC (bits salt) (bits Z)).elim (throw .domain) pure

def TwoStep.expand (p : TwoStep) (K_DK : Vector Bool p.mac.length) (q : Request p.mode) :
    Except Error (Vector Bool q.L) :=
  (KDF p.mac.PRF p.mode p.format K_DK q.Label q.Context q.IV q.L).mapError .expansion

/-- 5.1. -/
def TwoStep.KDM (p : TwoStep) (Z : Bytes) (q : Request p.mode) (salt : Salt := p.mac.defaultSalt) :
    Except Error (Vector Bool q.L) :=
  -- 1., 2.
  (p.extract Z salt).bind fun K_DK => p.expand K_DK q

/-- 5.3: all of `m` results, or the first error. -/
def all : {m : Nat} → {β : Fin m → Type} → ((i : Fin m) → Except Error (β i)) → Except Error ((i : Fin m) → β i)
  | 0, _, _ => pure fun i => i.elim0
  | _ + 1, _, f => (f 0).bind fun x => (all fun i => f i.succ).map fun xs => Fin.cases x xs

/-- 5.3: `FixedInfo` as the string that the KDF is given. -/
def TwoStep.fixedInfo (p : TwoStep) (q : Request p.mode) : Option Bits :=
  (p.format.template q.Label q.Context q.L).toOption.map Template.fixed

abbrev TwoStep.Distinct (p : TwoStep) {m : Nat} (q : Fin m → Request p.mode) : Prop :=
  ∀ i j, ∀ X ∈ p.fixedInfo (q i), X ∈ p.fixedInfo (q j) → i = j

/-- 5.3. -/
def TwoStep.multiple (p : TwoStep) (Z : Bytes) {m : Nat} (q : Fin m → Request p.mode)
    (salt : Salt := p.mac.defaultSalt) (_h : 2 ≤ m ∧ p.Distinct q := by bound) :
    Except Error ((i : Fin m) → Vector Bool (q i).L) :=
  -- 1.
  (p.extract Z salt).bind fun K_DK =>
    -- 2., 2.1., 3., 3.1.
    all fun i => p.expand K_DK (q i)

/-! ## 7 Selecting hash functions and MAC algorithms -/

/-- 7: the security strengths `s` that a choice supports, as in the last columns of Tables 1 to 5. -/
def Auxiliary.Supports (a : Auxiliary) (s : Nat) : Prop :=
  112 ≤ s ∧ s ≤ match a with
    | hash f | hmac f _ => 8 * f.output
    | kmac .KMAC128 .. => 128
    | kmac .KMAC256 .. => 256

def Extractor.Supports (e : Extractor) (s : Nat) : Prop := 112 ≤ s ∧ s ≤ e.length

end Standards.Sp80056cSecond
