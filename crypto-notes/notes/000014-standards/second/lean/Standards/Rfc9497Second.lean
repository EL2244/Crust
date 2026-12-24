import Standards.Rfc9497Second.Lemmas
import Standards.Sec1
import Standards.Sp80056a

/-!
# RFC 9497, Oblivious Pseudorandom Functions Using Prime-Order Groups (December 2023), second text

The protocols are written for any scalars `S` and elements `G` with the operations `+`, `•` and `0`, so that the same
definitions apply to a module of Mathlib and to the groups of section 4. `=` is equality in the group. A string
carries a bound on its length, which makes every hash function total. Batches come first, and the functions that the
text prints are the batches of one.
-/
namespace Standards.Rfc9497Second
open Rfc8032 (ascii SHAKE256)

/-! ## 1 Notation -/

/-- 1.2: the strings of at most `n` bytes, with `||` as `++`. -/
abbrev Upto (n : Nat) := {x : Bytes // x.length ≤ n}

instance {m n : Nat} : HAppend (Upto m) (Upto n) (Upto (m + n)) :=
  ⟨fun x y => ⟨x.val ++ y.val, by have := x.property; have := y.property; simp; omega⟩⟩

def Upto.within {m n : Nat} (x : Upto m) (h : m ≤ n := by decide +kernel) : Upto n := ⟨x.val, Nat.le_trans x.property h⟩

def exactly {n : Nat} (x : Vector Byte n) : Upto n := ⟨x, by simp⟩

def literal (s : String) : Upto (ascii s).length := ⟨ascii s, Nat.le_refl _⟩

/-- 1.2: `I2OSP(i, 2)`. -/
def twoBytes (i : Nat) (h : i < 2 ^ 16 := by bound) : Upto 2 :=
  exactly #v[.ofNatLT (i / 256) (by omega), .ofNatLT (i % 256) (by omega)]

/-- 1.2: PrivateInput and PublicInput. -/
abbrev Input := Upto (2 ^ 16 - 1)

/-- 1.2: `I2OSP(len(x), 2) || x`. -/
def framed (x : Input) : Upto (2 + (2 ^ 16 - 1)) := twoBytes x.val.length (by have := x.property; omega) ++ x

/-! ## 2 Preliminaries -/

/-- 5.3. -/
inductive Error
  | verify | deserialize | inputValidation | invalidInput | inverse | deriveKeyPair
  deriving DecidableEq

/-- 2: the domain separation tags and the inputs of the hash functions. -/
abbrev Tag := Upto 255
abbrev Message := Upto (2 ^ 19)

/-- 2: a group and a hash function, as section 4 pairs them under an identifier. `element?` and `scalar?` undo
the serializations where they can. -/
structure Suite (S G : Type) where
  identifier : Upto 233
  generator : G
  hashToGroup : Tag → Message → G
  hashToScalar : Tag → Message → S
  (Ne Ns Nh : Nat)
  serializeElement : G → Input
  element? : Vector Byte Ne → Option G
  serializeScalar : S → Vector Byte Ns
  scalar? : Vector Byte Ns → Option S
  hash : Message → Vector Byte Nh
  short : Nh ≤ 2 ^ 16 - 1 := by decide

/-- Table 1. -/
inductive Mode | oprf | voprf | poprf

def Mode.value : Mode → Byte
  | oprf => 0x00
  | voprf => 0x01
  | poprf => 0x02

/-- 3.1. -/
def contextString (mode : Mode) (identifier : Upto 233) : Upto 242 :=
  (literal "OPRFV1-" ++ exactly #v[mode.value] ++ literal "-" ++ identifier).within

section
variable {S G : Type} [Zero S] [Add S] [Sub S] [Mul S] [Inv S] [DecidableEq S]
  [Zero G] [Add G] [SMul S G] [DecidableEq G] {m : Nat}

/-- 2.1: the values of `RandomScalar()`. -/
abbrev NonZero (S : Type) [Zero S] := {s : S // s ≠ 0}

/-- 2.1. -/
def Suite.deserializeElement (X : Suite S G) (buf : Bytes) : Except Error G :=
  if h : buf.length = X.Ne then
    match X.element? (first X.Ne buf) with
    | some A => if A = 0 then throw .inputValidation else pure A
    | none => throw .inputValidation
  else throw .inputValidation

def Suite.deserializeScalar (X : Suite S G) (buf : Bytes) : Except Error S :=
  if h : buf.length = X.Ns then (X.scalar? (first X.Ns buf)).elim (throw .deserialize) pure else throw .deserialize

/-- 3.2: what the two parties share, a suite and a mode. -/
structure Context (S G : Type) extends Suite S G where
  mode : Mode

namespace Context
variable (Γ : Context S G)

def string : Upto 242 := contextString Γ.mode Γ.identifier

/-- 4: the hash functions with the tags that all suites give them. -/
def toGroup (x : Message) : G := Γ.hashToGroup (literal "HashToGroup-" ++ Γ.string).within x
def toScalar (x : Message) : S := Γ.hashToScalar (literal "HashToScalar-" ++ Γ.string).within x

/-- 2.2: an element as the transcripts hold it. -/
def framedElement (A : G) : Upto (2 + (2 ^ 16 - 1)) := framed (Γ.serializeElement A)

end Context

/-- 2.2.1: the number of inputs to one proof. -/
class Batch (m : Nat) : Prop where
  nonempty : 0 < m
  indexed : m ≤ 2 ^ 16

instance : Batch 1 := ⟨by decide, by decide⟩

/-- 2.2.1: the DLEQ inputs, and what a proof shows of them. -/
structure Statement (G : Type) (m : Nat) where
  (A B : G)
  (C D : Vector G m)

def Statement.Holds (x : Statement G m) (k : S) : Prop := k • x.A = x.B ∧ ∀ i : Fin m, k • x.C[i] = x.D[i]

structure Proof (S : Type) where
  (c s : S)

/-- 2.2.1: the sum of the `d[i] * P[i]`. -/
def combination (d : Vector S m) (P : Vector G m) : G := (Vector.ofFn fun i : Fin m => d[i] • P[i]).sum

namespace Context
variable (Γ : Context S G) [b : Batch m]

/-- 2.2.1: the parts that `ComputeCompositesFast` and `ComputeComposites` share. -/
def seed (B : G) : Input :=
  (exactly (Γ.hash (Γ.framedElement B ++ framed (literal "Seed-" ++ Γ.string).within).within)).within Γ.short

def weights (x : Statement G m) : Vector S m :=
  let seed := Γ.seed x.B
  .ofFn fun i => Γ.toScalar (framed seed ++ twoBytes i (Nat.lt_of_lt_of_le i.isLt b.indexed) ++
    Γ.framedElement x.C[i] ++ Γ.framedElement x.D[i] ++ literal "Composite").within

/-- 2.2.1. -/
def compositesFast (k : S) (x : Statement G m) : G × G :=
  let M := combination (Γ.weights x) x.C
  (M, k • M)

/-- 2.2.2. -/
def composites (x : Statement G m) : G × G :=
  let d := Γ.weights x
  (combination d x.C, combination d x.D)

/-- 2.2.1: the part that `GenerateProof` and `VerifyProof` share. -/
def challenge (B M Z t₂ t₃ : G) : S :=
  Γ.toScalar (Γ.framedElement B ++ Γ.framedElement M ++ Γ.framedElement Z ++ Γ.framedElement t₂ ++
    Γ.framedElement t₃ ++ literal "Challenge").within

/-- 2.2.1. -/
def prove (k : S) (x : Statement G m) (r : NonZero S) : Proof S :=
  let (M, Z) := Γ.compositesFast k x
  let c := Γ.challenge x.B M Z (r.val • x.A) (r.val • M)
  { c, s := r.val - c * k }

/-- 2.2.2. -/
def Accepts (x : Statement G m) (π : Proof S) : Prop :=
  let MZ := Γ.composites x
  Γ.challenge x.B MZ.1 MZ.2 (π.s • x.A + π.c • x.B) (π.s • MZ.1 + π.c • MZ.2) = π.c

instance (x : Statement G m) (π : Proof S) : Decidable (Γ.Accepts x π) := by unfold Accepts; infer_instance

end Context

/-! ## 3 Protocol -/

/-- 3.2. -/
structure KeyPair (S G : Type) where
  skS : S
  pkS : G

def Suite.keyPair (X : Suite S G) (skS : S) : KeyPair S G := ⟨skS, skS • X.generator⟩

def Suite.generateKeyPair (X : Suite S G) (random : NonZero S) : KeyPair S G := X.keyPair random.val

/-- 3.2: the six setup functions. A client holds the public key in the verifiable modes. -/
structure Server (S G : Type) extends Context S G where
  skS : S

abbrev Mode.ClientKey (G : Type) : Mode → Type
  | oprf => Unit
  | voprf | poprf => G

structure Client (S G : Type) extends Context S G where
  pkS : mode.ClientKey G

def Suite.setupServer (X : Suite S G) (mode : Mode) (skS : S) : Server S G := { X with mode, skS }
def Suite.setupClient (X : Suite S G) (mode : Mode) (pkS : mode.ClientKey G) : Client S G := { X with mode, pkS }

/-- 3.3.1: what a client keeps between its two steps. -/
structure Blinded (S G : Type) [Zero S] where
  input : Input
  blind : NonZero S
  element : G

namespace Context
variable (Γ : Context S G)

/-- 3.2.1: the private key is the first of 256 candidates that is not zero. -/
def candidate (seed : Upto 255) (info : Input) (counter : Byte) : S :=
  Γ.hashToScalar (literal "DeriveKeyPair" ++ Γ.string).within (seed ++ framed info ++ exactly #v[counter]).within

def deriveFrom (seed : Upto 255) (info : Input) : Except Error (KeyPair S G) :=
  let found := (List.finRange 256).findSome? fun counter =>
    let skS := Γ.candidate seed info (.ofFin counter)
    if skS = 0 then none else some skS
  found.elim (throw .deriveKeyPair) fun skS => pure (Γ.keyPair skS)

def deriveKeyPair (seed : Vector Byte 32) (info : Input) : Except Error (KeyPair S G) :=
  Γ.deriveFrom (exactly seed).within info

/-- 3.3. -/
def serializeProof (π : Proof S) : Vector Byte (Γ.Ns + Γ.Ns) := Γ.serializeScalar π.c ++ Γ.serializeScalar π.s

def deserializeProof (buf : Bytes) : Except Error (Proof S) :=
  if h : Γ.Ns ≤ buf.length then
    Proof.mk <$> Γ.deserializeScalar (first Γ.Ns buf) <*> Γ.deserializeScalar (buf.drop Γ.Ns)
  else throw .deserialize

/-- 3.3.1: the element that an input maps to, the last step of all `Finalize` and `Evaluate` functions, where only
3.3.3 has `info`, and the removal of the blind. -/
def inputElement (input : Input) : Except Error G :=
  let P := Γ.toGroup input.within
  if P = 0 then throw .invalidInput else pure P

def output (input : Input) (info : Option Input) (N : G) : Vector Byte Γ.Nh :=
  Γ.hash (framed input ++ info.elim ⟨[], by simp⟩ framed ++ Γ.framedElement N ++ literal "Finalize").within

def unblind (info : Option Input) (x : Blinded S G) (evaluated : G) : Vector Byte Γ.Nh :=
  Γ.output x.input info (x.blind.val⁻¹ • evaluated)

/-- 3.3.1. -/
def blind (input : Input) (blind : NonZero S) : Except Error (Blinded S G) :=
  (fun P => ⟨input, blind, blind.val • P⟩) <$> Γ.inputElement input

def OPRF.blindEvaluate (skS : S) (blinded : G) : G := skS • blinded

def OPRF.finalize (x : Blinded S G) (evaluated : G) : Vector Byte Γ.Nh := Γ.unblind none x evaluated

def OPRF.evaluate (skS : S) (input : Input) : Except Error (Vector Byte Γ.Nh) :=
  (fun P => Γ.output input none (skS • P)) <$> Γ.inputElement input

variable [Batch m]

/-- 3.3.2: the outputs of a batch, if the proof is accepted. -/
def unblindAll (info : Option Input) (xs : Vector (Blinded S G) m) (evaluated : Vector G m) (x : Statement G m)
    (π : Proof S) : Except Error (Vector (Vector Byte Γ.Nh) m) :=
  if Γ.Accepts x π then pure (.ofFn fun i => Γ.unblind info xs[i] evaluated[i]) else throw .verify

/-- 3.3.2. -/
def VOPRF.blindEvaluate (key : KeyPair S G) (blinded : Vector G m) (r : NonZero S) : Vector G m × Proof S :=
  let evaluated := blinded.map (key.skS • ·)
  (evaluated, Γ.prove key.skS ⟨Γ.generator, key.pkS, blinded, evaluated⟩ r)

def VOPRF.finalize (xs : Vector (Blinded S G) m) (evaluated : Vector G m) (pkS : G) (π : Proof S) :
    Except Error (Vector (Vector Byte Γ.Nh) m) :=
  Γ.unblindAll none xs evaluated ⟨Γ.generator, pkS, xs.map (·.element), evaluated⟩ π

/-- 3.3.3: the scalar `m`, and the tweaked keys of the client and the server. -/
def POPRF.tweak (info : Input) : S := Γ.toScalar (literal "Info" ++ framed info).within

def POPRF.tweakedKey (pkS : G) (info : Input) : Except Error G :=
  let key := POPRF.tweak Γ info • Γ.generator + pkS
  if key = 0 then throw .invalidInput else pure key

def POPRF.tweakedSecret (skS : S) (info : Input) : Except Error (NonZero S) :=
  let t := skS + POPRF.tweak Γ info
  if h : t = 0 then throw .inverse else pure ⟨t, h⟩

/-- 3.3.3. -/
def POPRF.blind (input info : Input) (pkS : G) (blind : NonZero S) : Except Error (Blinded S G × G) :=
  (fun key x => (x, key)) <$> POPRF.tweakedKey Γ pkS info <*> Γ.blind input blind

def POPRF.blindEvaluate (skS : S) (blinded : Vector G m) (info : Input) (r : NonZero S) :
    Except Error (Vector G m × Proof S) :=
  (fun t =>
    let evaluated := blinded.map (t.val⁻¹ • ·)
    (evaluated, Γ.prove t.val ⟨Γ.generator, t.val • Γ.generator, evaluated, blinded⟩ r)) <$>
  POPRF.tweakedSecret Γ skS info

def POPRF.finalize (xs : Vector (Blinded S G) m) (evaluated : Vector G m) (π : Proof S) (info : Input)
    (tweakedKey : G) : Except Error (Vector (Vector Byte Γ.Nh) m) :=
  Γ.unblindAll (some info) xs evaluated ⟨Γ.generator, tweakedKey, evaluated, xs.map (·.element)⟩ π

def POPRF.evaluate (skS : S) (input info : Input) : Except Error (Vector Byte Γ.Nh) :=
  (fun P t => Γ.output input (some info) (t.val⁻¹ • P)) <$> Γ.inputElement input <*> POPRF.tweakedSecret Γ skS info

end Context
end

/-! ## 4 Ciphersuites -/

/-- 4: `expand_message` on tags and messages. -/
def xmd (H : Hash) (n : Nat) (tag : Tag) (x : Message)
    (h : n ≤ 255 * H.L ∧ n ≤ 65535 ∧ H.B + 2 ^ 19 + 259 < H.max := by decide) : Vector Byte n :=
  (Rfc9380.expand_message_xmd H x tag n).get
    (isSome_xmd h.1 h.2.1 tag.property (by have := tag.property; have := x.property; omega))

def xof (n : Nat) (tag : Tag) (x : Message) (h : n ≤ 65535 := by decide) : Vector Byte n :=
  (Rfc9380.expand_message_xof SHAKE256 x tag n).get (isSome_xof h tag.property)

def fixed (H : Hash) (x : Message) (h : 2 ^ 19 < H.max := by decide) : Vector Byte H.L :=
  H x (Nat.lt_of_le_of_lt x.property h)

/-- 4.1: an element is its encoding, so that equal elements are equal strings. -/
def ristretto255.order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

instance : NeZero ristretto255.order := ⟨by decide +kernel⟩

namespace ristretto255
open Rfc9496.ristretto255 Fips180

structure Element where
  bytes : Vector Byte 32
  deriving DecidableEq

def representative (A : Element) : Extended F := (Decode A.bytes).elim identity id

instance : Zero Element := ⟨⟨Encode identity⟩⟩
instance : Add Element := ⟨fun A B => ⟨Encode (add (representative A) (representative B))⟩⟩
instance : SMul (GF order) Element := ⟨fun k A => ⟨Encode (mul k (representative A))⟩⟩

def suite : Suite (GF order) Element where
  identifier := (literal "ristretto255-SHA512").within
  generator := ⟨Encode generator⟩
  hashToGroup tag x := ⟨Encode (Derive (xmd SHA512.bytes 64 tag x))⟩
  hashToScalar tag x := .ofNat _ (natOfBytesLE (xmd SHA512.bytes 64 tag x))
  Ne := 32
  Ns := 32
  Nh := 64
  serializeElement A := (exactly A.bytes).within
  element? buf := (Decode buf).map fun _ => ⟨buf⟩
  serializeScalar s := s.bytesLE 32
  scalar? buf := GF.ofNat? _ (natOfBytesLE buf)
  hash x := fixed SHA512.bytes x

end ristretto255

/-- 4.2: as in 4.1. -/
def decaf448.order : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

instance : NeZero decaf448.order := ⟨by decide +kernel⟩

namespace decaf448
open Rfc9496.decaf448

structure Element where
  bytes : Vector Byte 56
  deriving DecidableEq

def representative (A : Element) : Extended F := (Decode A.bytes).elim identity id

instance : Zero Element := ⟨⟨Encode identity⟩⟩
instance : Add Element := ⟨fun A B => ⟨Encode (add (representative A) (representative B))⟩⟩
instance : SMul (GF order) Element := ⟨fun k A => ⟨Encode (mul k (representative A))⟩⟩

def suite : Suite (GF order) Element where
  identifier := (literal "decaf448-SHAKE256").within
  generator := ⟨Encode generator⟩
  hashToGroup tag x := ⟨Encode (Derive (xof 112 tag x))⟩
  hashToScalar tag x := .ofNat _ (natOfBytesLE (xof 64 tag x))
  Ne := 56
  Ns := 56
  Nh := 64
  serializeElement A := (exactly A.bytes).within
  element? buf := (Decode buf).map fun _ => ⟨buf⟩
  serializeScalar s := s.bytesLE 56
  scalar? buf := GF.ofNat? _ (natOfBytesLE buf)
  hash x := SHAKE256 x 64

end decaf448

/-- 4.3: what the suites of 4.3 to 4.5 have in common. -/
structure Points {q : Nat} [NeZero q] (T : Domain (.prime q)) where
  point : Point (.prime q)
  deriving DecidableEq

section
variable {q : Nat} [NeZero q] {T : Domain (.prime q)} {order : Nat} [NeZero order]

instance : Zero (Points T) := ⟨⟨none⟩⟩
instance : Add (Points T) := ⟨fun P Q => ⟨T.add P.point Q.point⟩⟩
instance : SMul (GF order) (Points T) := ⟨fun k P => ⟨T.mul k.val P.point⟩⟩

def nistSuite (T : Domain (.prime q)) (order : Nat) [NeZero order] (identifier : Upto 233) (H : Hash)
    (toCurve : Rfc9380.Suite (GF q) (Point (.prime q))) (L Ne Ns : Nat)
    (total : ∀ (tag : Tag) (x : Message), (toCurve.encode tag x).isSome)
    (h : L ≤ 255 * H.L ∧ L ≤ 65535 ∧ H.B + 2 ^ 19 + 259 < H.max := by decide)
    (sizes : Sec1.mlen (.prime q) < 65535 ∧ order ≤ 2 ^ (8 * Ns) ∧ H.L ≤ 2 ^ 16 - 1 := by decide +kernel) :
    Suite (GF order) (Points T) where
  identifier
  generator := ⟨some T.G⟩
  hashToGroup tag x := ⟨(toCurve.encode tag x).get (total tag x)⟩
  hashToScalar tag x := .ofNat _ (natOfBytesBE (xmd H L tag x h))
  Ne
  Ns
  Nh := H.L
  serializeElement P := ⟨Sec1.pointToOctets true P.point, by
    have := sizes.1; rcases P with ⟨_ | ⟨x, y⟩⟩ <;> simp [Sec1.pointToOctets]; omega⟩
  element? buf := do
    let P ← Sec1.octetsToPoint T.toCurve buf
    let Q ← Sp80056a.ECC.partialValidation T P.val
    return ⟨some Q⟩
  serializeScalar s := (s.bytesLE Ns sizes.2.1).reverse
  scalar? buf := GF.ofNat? _ (natOfBytesBE buf)
  hash x := fixed H x (by omega)
  short := sizes.2.2

end

/-- 4.3. -/
def P256.order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

instance : NeZero P256.order := ⟨by decide +kernel⟩

def P256.suite : Suite (GF P256.order) (Points Sp800186.P256) :=
  nistSuite _ _ (literal "P256-SHA256").within Fips180.SHA256.bytes Rfc9380.P256_XMD_SHA256_SSWU_RO
    (L := 48) (Ne := 33) (Ns := 32) fun tag x => isSome_encode rfl
      (isSome_xmd (by decide) (by decide) tag.property (by have := tag.property; have := x.property; simp; omega))

/-- 4.4. -/
def P384.order : Nat :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973

instance : NeZero P384.order := ⟨by decide +kernel⟩

def P384.suite : Suite (GF P384.order) (Points Sp800186.P384) :=
  nistSuite _ _ (literal "P384-SHA384").within Fips180.SHA384.bytes Rfc9380.P384_XMD_SHA384_SSWU_RO
    (L := 72) (Ne := 49) (Ns := 48) fun tag x => isSome_encode rfl
      (isSome_xmd (by decide) (by decide) tag.property (by have := tag.property; have := x.property; simp; omega))

/-- 4.5. -/
def P521.order : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

instance : NeZero P521.order := ⟨by decide +kernel⟩

def P521.suite : Suite (GF P521.order) (Points Sp800186.P521) :=
  nistSuite _ _ (literal "P521-SHA512").within Fips180.SHA512.bytes Rfc9380.P521_XMD_SHA512_SSWU_RO
    (L := 98) (Ne := 67) (Ns := 66) fun tag x => isSome_encode rfl
      (isSome_xmd (by decide) (by decide) tag.property (by have := tag.property; have := x.property; simp; omega))

/-- 4.7: the range as printed, and as errata 8392 and 8393 have it. -/
inductive Range | fromZero | fromOne

section
variable {p : Nat} [NeZero p] {G : Type}

def Range.Contains : Range → GF p → Prop
  | fromZero, _ => True
  | fromOne, s => s ≠ 0

instance (R : Range) (s : GF p) : Decidable (R.Contains s) := by cases R <;> unfold Range.Contains <;> infer_instance

/-- 4.7.1: the first draw from `i` on that fails or is the serialization of a scalar in the range. -/
def Suite.rejectionSampling (X : Suite (GF p) G) (R : Range) (draws : Nat → RBG X.Ns) (i : Nat := 0) :
    IfEnds (Option (GF p)) :=
  match (draws i).map fun buf => (X.scalar? buf).filter (R.Contains ·) with
  | none => some none
  | some (some s) => some (some s)
  | some none => X.rejectionSampling R draws (i + 1)
partial_fixpoint

/-- 4.7.1: the condition of the optimization, with both sides squared, and its result. -/
abbrev NearPower (p b : Nat) : Prop := (p - 2 ^ b : Int) * (p - 2 ^ b) < 2 ^ b

def withoutRejection (p : Nat) [NeZero p] {b : Nat} (random : Fin (2 ^ b)) (_h : NearPower p b := by decide +kernel) :
    GF p := .ofNat p random

/-- 4.7.2: `L`, with the inner quotient exact or rounded down. -/
def extraLength (p : Nat) : Nat := ceilDiv (3 * Sec1.clog2 p) 16
def extraLength' (p : Nat) : Nat := ceilDiv (3 * Sec1.clog2 p / 2) 8

/-- 4.7.2: `integer` is the order of the bytes. -/
def withExtraBits (p : Nat) [NeZero p] (R : Range) (integer : Bytes → Nat) (random : RBG (extraLength p)) :
    Option (GF p) :=
  random.map fun buf => match R with
    | .fromZero => .ofNat p (integer buf)
    | .fromOne => .ofNat p (integer buf % (p - 1) + 1)

end

/-! ## 5 Application considerations -/

/-- 5.1. -/
abbrev WithinLimit (x : Input) : Prop := x.val.length < 2 ^ 16 - 1

end Standards.Rfc9497Second
