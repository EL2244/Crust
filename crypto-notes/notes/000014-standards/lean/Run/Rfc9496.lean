import Run.Curve
import Standards.Rfc9496

/-! Elements are given and returned as encodings, except where an operation's name ends in `-internal`. -/
namespace Run.Rfc9496
open Standards Standards.Rfc9496 Run.Field Run.Curve

structure Group (p l n : Nat) where
  (identity generator : Extended (GF p))
  (add sub : Extended (GF p) → Extended (GF p) → Extended (GF p))
  neg : Extended (GF p) → Extended (GF p)
  mul : GF l → Extended (GF p) → Extended (GF p)
  multiMul : List (GF l × Extended (GF p)) → Extended (GF p)
  SQRT_RATIO_M1 : GF p → GF p → Bool × GF p
  Decode : Bytes → Option (Extended (GF p))
  Encode : Extended (GF p) → Vector Byte n
  Equals : Extended (GF p) → Extended (GF p) → Bool
  MAP : Vector Byte n → Extended (GF p)
  Derive : Vector Byte (2 * n) → Extended (GF p)
  decodeScalar : Vector Byte n → Option (GF l)
  encodeScalar : GF l → Vector Byte n
  scalarOfUniform : Vector Byte 64 → GF l

variable {p l n : Nat} [NeZero p]

def internal : List Value → Option (Extended (GF p))
  | [.int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat t)] =>
    do some ⟨← GF.ofNat? p x, ← GF.ofNat? p y, ← GF.ofNat? p z, ← GF.ofNat? p t⟩
  | _ => none

def Group.ops (G : Group p l n) (name : String) : List Op :=
  let out (P : Extended (GF p)) : Value := .bytes (G.Encode P)
  List.map (fun ((s, f) : Op) => (name ++ "-" ++ s, f)) [
  -- The generator added to the identity i times, and its multiple by i.
  ("multiple", fun
    | [.int (.ofNat i)] => do
      some [out (Nat.repeat (G.add · G.generator) i G.identity), out (G.mul (← GF.ofNat? l i) G.generator)]
    | _ => none),
  ("decode", fun | [.bytes b] => some [(G.Decode b).elim .fail out] | _ => none),
  ("decode-internal", fun | [.bytes b] => some ((G.Decode b).elim [.fail] extended) | _ => none),
  ("encode-internal", fun x => do some [out (← internal x)]),
  ("equals-internal", fun x => do some [.bits [G.Equals (← internal (x.take 4)) (← internal (x.drop 4))]]),
  ("derive", fun | [.bytes b] => do some [out (G.Derive (← vector? _ b))] | _ => none),
  ("map", fun | [.bytes b] => do some [out (G.MAP (← vector? _ b))] | _ => none),
  ("operations", fun
    | [.bytes a, .bytes b, .bytes s] => do
      let (P, Q, s) := (← G.Decode a, ← G.Decode b, ← G.decodeScalar (← vector? _ s))
      some [out (G.add P Q), out (G.sub P Q), out (G.neg P), out (G.mul s P),
        .bits [G.Equals P Q, G.Equals (G.sub (G.add P Q) Q) P]]
    | _ => none),
  ("multi", fun
    | [.int (.ofNat a), .bytes P, .int (.ofNat b), .bytes Q] => do
      some [out (G.multiMul [(← GF.ofNat? l a, ← G.Decode P), (← GF.ofNat? l b, ← G.Decode Q)])]
    | _ => none),
  ("sqrt", fun
    | [.bytes u, .bytes v] => do
      let (was_square, r) := G.SQRT_RATIO_M1 (← GF.ofNat? p (natOfBytesLE u)) (← GF.ofNat? p (natOfBytesLE v))
      some [.bits [was_square], .bytes (bytesLE (n := n) (.ofNat _ r.val))]
    | _ => none),
  ("scalar", fun
    | [.bytes b] => do some [(G.decodeScalar (← vector? _ b)).elim .fail (.bytes <| G.encodeScalar ·)]
    | _ => none),
  ("scalar-uniform", fun
    | [.bytes b] => do some [.bytes (G.encodeScalar (G.scalarOfUniform (← vector? _ b)))]
    | _ => none)]

def ops : List Op :=
  (open ristretto255 in Group.ops ⟨identity, generator, add, sub, neg, mul, multiMul, SQRT_RATIO_M1, Decode, Encode,
    Equals, MAP, Derive, decodeScalar, encodeScalar, scalarOfUniform⟩ "ristretto255") ++
  (open decaf448 in Group.ops ⟨identity, generator, add, sub, neg, mul, multiMul, SQRT_RATIO_M1, Decode, Encode,
    Equals, MAP, Derive, decodeScalar, encodeScalar, scalarOfUniform⟩ "decaf448") ++ [
  op "ct" 2 fun x => [.bits [IS_NEGATIVE x[0], CT_EQ x[0] x[1]], elem (CT_ABS x[0]),
    elem (CT_SELECT x[0] true x[1]), elem (CT_SELECT x[0] false x[1])],
  ("slice", fun
    | [.bytes b, .int (.ofNat A), .int (.ofNat B)] => if h : _ then some [.bytes (slice b A B h)] else none
    | _ => none)]

end Run.Rfc9496
