import Run.Curve
import Standards.Rfc8032.Requirements

/-! A scheme is given by a number, 0 for the plain one, 1 for ctx and 2 for ph, and a context. -/
namespace Run.Rfc8032
open Standards Standards.Rfc7748 Standards.Rfc8032 Run.Field Run.Curve

def context (C : Bytes) : Option Context := if h : _ then some ⟨C, h⟩ else none
def verdict (b : Option Bool) : Value := if b = some true then .int 1 else .fail
def octetsOr {n : Nat} (x : Option (Vector Byte n)) : Value := x.elim .fail (.bytes ·)
/-- What the two curves have in common. `none` is a scheme that section 5 does not have. -/
structure Family (p b : Nat) where
  publicKey : Vector Byte (b / 8) → Vector Byte (b / 8)
  keyGeneration : RBG (b / 8) → Option (Vector Byte (b / 8) × Vector Byte (b / 8))
  secretScalar : Vector Byte (b / 8) → Nat
  sign : Nat → Bytes → Vector Byte (b / 8) → Bytes → Option (Vector Byte (b / 4))
  verify : Equation → Nat → Bytes → Vector Byte (b / 8) → Bytes → Vector Byte (b / 4) → Option Bool
  parameters : Nat → Bytes → Option (EdDSA p b)
  encode : GF p × GF p → Vector Byte (b / 8)
  decode : Vector Byte (b / 8) → Option (GF p × GF p)
  sqrt : GF p → Option (GF p)
  mul : Nat → GF p × GF p → GF p × GF p
  /-- The sum and the double of points with the given third coordinates, and any further coordinate over z. -/
  formulas : GF p × GF p → GF p → GF p × GF p → GF p → List Value

def family {p b : Nat} [NeZero p] (name : String) (F : Family p b) : List Op :=
  let keys (r : Option (Vector Byte (b / 8) × Vector Byte (b / 8))) : List Value :=
    r.elim [.fail] fun (k, A) => [.bytes k, .bytes A]
  let bits (k : Bytes) := vector? b (bitsOfBytesLsb k)
  [(name ++ "-public", fun
    | [.bytes k] => do let k ← vector? _ k; some (.bytes (F.publicKey k) :: keys (F.keyGeneration k))
    | [.fail] => some (keys (F.keyGeneration none))
    | _ => none),
  (name ++ "-scalar", fun | [.bytes k] => do some [.int (F.secretScalar (← vector? _ k))] | _ => none),
  (name ++ "-sign", fun
    | [.int (.ofNat v), .bytes C, .bytes k, .bytes M] => do some [octetsOr (F.sign v C (← vector? _ k) M)]
    | _ => none),
  -- The multiplied equation and the plain one. A key or signature of another length is refused.
  (name ++ "-verify", fun
    | [.int (.ofNat v), .bytes C, .bytes A, .bytes M, .bytes σ] =>
      some ([.multiplied, .plain].map fun e => verdict do F.verify e v C (← vector? _ A) M (← vector? _ σ))
    | _ => none),
  (name ++ "-multiplied", fun
    | [.int (.ofNat v), .bytes C, .bytes A, .bytes M, .bytes σ] =>
      some [verdict do F.verify .multiplied v C (← vector? _ A) M (← vector? _ σ)]
    | _ => none),
  (name ++ "-decode", fun | [.bytes s] => some (point ((vector? _ s).bind F.decode)) | _ => none),
  (name ++ "-encode", fun
    | [.int (.ofNat x), .int (.ofNat y)] => do some [.bytes (F.encode (← GF.ofNat? p x, ← GF.ofNat? p y))]
    | _ => none),
  (name ++ "-sqrt", fun | [.int (.ofNat a)] => do some [(F.sqrt (← GF.ofNat? p a)).elim .fail elem] | _ => none),
  (name ++ "-mul", fun
    | [.int (.ofNat k), .int (.ofNat x), .int (.ofNat y)] => do some (pair (F.mul k (← GF.ofNat? p x, ← GF.ofNat? p y)))
    | _ => none),
  (name ++ "-formulas", fun
    | [.int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat x'), .int (.ofNat y'), .int (.ofNat z')] => do
      some (F.formulas (← GF.ofNat? p x, ← GF.ofNat? p y) (← GF.ofNat? p z) (← GF.ofNat? p x', ← GF.ofNat? p y')
        (← GF.ofNat? p z'))
    | _ => none),
  -- Section 3 with the parameters of the table: as it is written, and from the hash of the key without a prefix.
  (name ++ "-generic", fun
    | [.int (.ofNat v), .bytes C, .bytes k, .bytes h, .bits M] => do
      let (X, k, h) := (← F.parameters v C, ← bits k, ← vector? _ (bitsOfBytesLsb h))
      if hM : ∃ _, _ then
        some [.bytes (octets (X.publicKey k)), .bytes (octets (X.sign k M hM)),
          .bytes (octets (X.pureSign h (X.PH M hM.1) hM.2))]
      else none
    | _ => none)]

def scheme25519 (v : Nat) (C : Bytes) : Option Ed25519.Scheme :=
  match v with
  | 0 => if C = [] then some .Ed25519 else none
  | 1 => .Ed25519ctx <$> context C
  | _ => .Ed25519ph <$> context C

def scheme448 (v : Nat) (C : Bytes) : Option Ed448.Scheme :=
  if v = 0 then .Ed448 <$> context C else .Ed448ph <$> context C

open Ed25519 in
def ed25519 : Family p25519 256 where
  publicKey := publicKey
  keyGeneration := keyGeneration
  secretScalar := secretScalar
  sign v C k M := do if h : Short M then some (sign (← scheme25519 v C) k M h) else none
  verify e v C A M σ := do if h : Short M then some (verify e (← scheme25519 v C) A M σ h) else none
  parameters v C := (·.parameters) <$> scheme25519 v C
  encode := encode
  decode := decode
  sqrt := Ed25519.sqrt
  mul := mul
  formulas P z Q z' :=
    let (P, Q) : Extended F × Extended F :=
      (⟨P.1 * z, P.2 * z, z, P.1 * P.2 * z⟩, ⟨Q.1 * z', Q.2 * z', z', Q.1 * Q.2 * z'⟩)
    [add P Q, double Q].flatMap fun R => pair R.toAffine ++ [elem (R.t / R.z)]

open Ed448 in
def ed448 : Family p448 456 where
  publicKey := publicKey
  keyGeneration := keyGeneration
  secretScalar := secretScalar
  sign v C k M := do some (sign (← scheme448 v C) k M)
  verify e v C A M σ := do some (verify e (← scheme448 v C) A M σ)
  parameters v C := (·.parameters (2 ^ 64)) <$> scheme448 v C
  encode := encode
  decode := decode
  sqrt := Ed448.sqrt
  mul := mul
  formulas P z Q z' :=
    let (P, Q) : Projective × Projective := (⟨P.1 * z, P.2 * z, z⟩, ⟨Q.1 * z', Q.2 * z', z'⟩)
    [add P Q, double Q].flatMap fun R => pair R.toAffine

/-- Section 3 on a small curve. Field elements are encoded with their most significant bit first, `H` is SHAKE256,
and `PH` reverses the string. -/
def small (p b c n L : Nat) (d a : GF p) (B : GF p × GF p) : Option (EdDSA p b) :=
  if sizes : _ then some {
    encoding x := bitsMsb (.ofNat _ x.val), max := 1000, H x _ := Fips202.SHAKE256 x _, c, n, d, a, B, L
    PH x _ := x.reverse, sizes }
  else none

def nat : Value → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

instance (v : Ed25519.Scheme) : Decidable (v.RecommendedContext) := by
  unfold Ed25519.Scheme.RecommendedContext; split <;> infer_instance
instance (v : Ed25519.Scheme) : Decidable (v.RecommendedVariant) := by
  unfold Ed25519.Scheme.RecommendedVariant; split <;> infer_instance
instance (v : Ed448.Scheme) : Decidable (v.RecommendedVariant) := by
  unfold Ed448.Scheme.RecommendedVariant; split <;> infer_instance
instance (v : Ed25519.Scheme) : Decidable (v.RecommendedWithContexts) := by
  unfold Ed25519.Scheme.RecommendedWithContexts; split <;> infer_instance
instance (l : List Context) : Decidable (RecommendedContexts l) := by unfold RecommendedContexts; infer_instance
instance (level v) : Decidable (RecommendedScheme level v) := by unfold RecommendedScheme; split <;> infer_instance

def ops : List Op := family "Ed25519" ed25519 ++ family "Ed448" ed448 ++ [
  ("small", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat b), c, n, L, d, a, x, y, .bits k, .bits M, .bits A, .bits σ] => do
      let e (v : Value) := GF.ofNat (p + 1) <$> nat v
      let X ← small (p + 1) b (← nat c) (← nat n) (← nat L) (← e d) (← e a) (← e x, ← e y)
      let (k, A) := (← vector? _ k, ← vector? _ A)
      if hM : ∃ _, _ then
        some ([.bits (X.publicKey k), .bits (X.sign k M hM), verdict (X.verify A M (← vector? _ σ) hM)] ++
          point (X.parsePoint A))
      else none
    | _ => none),
  ("RecommendedParameters", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat b), .int (.ofNat a)] => do
      let X ← small (p + 1) b 0 0 1 0 (← GF.ofNat? _ a) (0, 1)
      some [@truth X.RecommendedParameters instDecidableAnd]
    | _ => none),
  ("Ed25519-recommended", fun
    | [.int (.ofNat v), .bytes C] => do
      let v ← scheme25519 v C; some [truth v.RecommendedContext, truth v.RecommendedVariant]
    | _ => none),
  ("Ed448-recommended", fun
    | [.int (.ofNat v), .bytes C] => do some [truth (← scheme448 v C).RecommendedVariant]
    | _ => none),
  ("constants", fun | [] => some [.bytes defaultContext, .int Ed25519.strength, .int Ed448.strength] | _ => none),
  ("RecommendedContexts", fun l => do
    some [truth (RecommendedContexts (← l.mapM fun | .bytes C => context C | _ => none))]),
  ("RecommendedWithContexts", fun
    | [.int (.ofNat v), .bytes C] => do some [truth (← scheme25519 v C).RecommendedWithContexts]
    | _ => none),
  ("RecommendedScheme", fun
    | [.int (.ofNat level), .int 25519, .int (.ofNat v), .bytes C] => do
      some [truth (RecommendedScheme level (.inl (← scheme25519 v C)))]
    | [.int (.ofNat level), .int 448, .int (.ofNat v), .bytes C] => do
      some [truth (RecommendedScheme level (.inr (← scheme448 v C)))]
    | _ => none),
  ("octets", fun | [.bits s] => some [.bytes (octets s)] | _ => none),
  ("dom", fun
    | [.bytes [x], .bytes y] => do some [.bytes (dom2 x (← context y)), .bytes (dom4 x (← context y))]
    | _ => none),
  ("SHAKE256", fun | [.bytes x, .int (.ofNat y)] => some [.bytes (SHAKE256 x y)] | _ => none),
  ("6-verify", fun
    | [.bytes A, .bytes M, .bytes σ] =>
      some [verdict do if h : _ then some (Illustration.verify (← vector? _ A) M (← vector? _ σ) h) else none]
    | _ => none),
  ("6-decode", fun | [.bytes s] => do some (point (Illustration.decode (← vector? _ s))) | _ => none)]

end Run.Rfc8032
