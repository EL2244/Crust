import Run.Curve
import Standards.Rfc8032Second

/-! `NAME-sign key message context` gives the public key and the signature. `NAME-verify key message signature
context` gives two bits, for the equation with the cofactor and the one without, and `NAME-multiplied` gives the
first. A refused input is `fail` in signing and 0 in verification. -/
namespace Run.Rfc8032Second
open Standards Standards.Rfc8032Second Run.Curve Run.Field

def bytes (x : Option Bytes) : Value := x.elim .fail .bytes

def scheme (name : String) (n : Nat)
    (pub : Vector Byte n → Vector Byte n) (sign : Vector Byte n → Bytes → Bytes → Option Bytes)
    (verify : Equation → Vector Byte n → Bytes → Vector Byte (2 * n) → Bytes → Option Bool) : List Op := [
  (name ++ "-sign", fun
    | [.bytes k, .bytes M, .bytes C] => do
      let key ← vector? n k
      some [.bytes (pub key), bytes (sign key M C)]
    | _ => none),
  (name ++ "-verify", fun
    | [.bytes A, .bytes M, .bytes σ, .bytes C] =>
      let text (e : Equation) := do verify e (← vector? n A) M (← vector? (2 * n) σ) C
      some [.bits ([text .withCofactor, text .withoutCofactor].map (· == some true))]
    | _ => none),
  (name ++ "-multiplied", fun
    | [.bytes A, .bytes M, .bytes σ, .bytes C] =>
      some [.bits [(do verify .withCofactor (← vector? n A) M (← vector? (2 * n) σ) C) == some true]]
    | _ => none)]

/-- `NAME-decode s` gives the decoded point, encoded again. -/
def curve {p : Nat} [NeZero p] (name : String) (n : Nat)
    (decode : Vector Byte n → Option (GF p × GF p)) (encode : GF p × GF p → Vector Byte n)
    (sqrt : GF p → Option (GF p)) : List Op := [
  (name ++ "-decode", fun
    | [.bytes s] => some [bytes do encode (← decode (← vector? n s))]
    | _ => none),
  (name ++ "-sqrt", fun
    | [.int (.ofNat a)] => some [(sqrt (.ofNat p a)).elim .fail elem]
    | _ => none)]

open Ed25519 in
def ops25519 : List Op := [
  ("Ed25519-add", fun
    | [.int (.ofNat x), .int (.ofNat y), .int (.ofNat u), .int (.ofNat v), .int (.ofNat z)] =>
      let f := GF.ofNat p
      let P : Extended F := ⟨f x * f z, f y * f z, f z, f x * f y * f z⟩
      some ([add P P, add P (.ofAffine (f u, f v)), double P].flatMap fun R => pair R.toAffine ++ [elem (R.t / R.z)])
    | _ => none)]

open Ed448 in
def ops448 : List Op := [
  ("Ed448-add", fun
    | [.int (.ofNat x), .int (.ofNat y), .int (.ofNat u), .int (.ofNat v), .int (.ofNat z)] =>
      let f := GF.ofNat p
      let P : Projective := (f x * f z, f y * f z, f z)
      some ([add P P, add P (f u, f v, 1), double P].flatMap fun (X, Y, Z) => pair (X / Z, Y / Z))
    | _ => none)]

def ops : List Op := ops25519 ++ ops448 ++
  curve "Ed25519" 32 Ed25519.decode Ed25519.encode Ed25519.sqrt ++
  curve "Ed448" 57 Ed448.decode Ed448.encode Ed448.sqrt ++
  scheme "Ed25519" 32 Ed25519.publicKey
    (fun k M C => if h : C = [] ∧ _ then some (Ed25519.sign k M h.2) else none)
    (fun e A M σ C => if h : C = [] ∧ _ then some (Ed25519.verify e A M σ h.2) else none) ++
  scheme "Ed25519ctx" 32 Ed25519.publicKey
    (fun k M C => if h : _ then some (Ed25519ctx.sign k M C h) else none)
    (fun e A M σ C => if h : _ then some (Ed25519ctx.verify e A M σ C h) else none) ++
  scheme "Ed25519ph" 32 Ed25519.publicKey
    (fun k M C => if h : _ then some (Ed25519ph.sign k M C h) else none)
    (fun e A M σ C => if h : _ then some (Ed25519ph.verify e A M σ C h) else none) ++
  scheme "Ed448" 57 Ed448.publicKey
    (fun k M C => if h : _ then some (Ed448.sign k M C h) else none)
    (fun e A M σ C => if h : _ then some (Ed448.verify e A M σ C h) else none) ++
  scheme "Ed448ph" 57 Ed448.publicKey
    (fun k M C => if h : _ then some (Ed448ph.sign k M C h) else none)
    (fun e A M σ C => if h : _ then some (Ed448ph.verify e A M σ C h) else none)

end Run.Rfc8032Second
