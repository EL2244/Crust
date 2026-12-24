import Run.Curve
import Standards.Rfc9496Second

/-! Field elements and scalars are numbers, and an internal representation is four of them. Each name begins
with `second.`. -/
namespace Run.Rfc9496Second
open Standards Standards.Rfc9496Second Run.Field

/-- What the two groups define. -/
structure Group (p l n : Nat) where
  constants : List (GF p)
  (identity generator : Extended (GF p))
  (add sub : Extended (GF p) → Extended (GF p) → Extended (GF p))
  neg : Extended (GF p) → Extended (GF p)
  mul : GF l → Extended (GF p) → Extended (GF p)
  multiMul : List (GF l × Extended (GF p)) → Extended (GF p)
  sqrt : GF p → GF p → Bool × GF p
  decode : Bytes → Option (Extended (GF p))
  encode : Extended (GF p) → Vector Byte n
  equals : Extended (GF p) → Extended (GF p) → Bool
  map : Vector Byte n → Extended (GF p)
  derive : Vector Byte (2 * n) → Extended (GF p)
  decodeScalar : Vector Byte n → Option (GF l)
  encodeScalar : GF l → Vector Byte n
  deriveScalar : Vector Byte 64 → GF l

def number (p : Nat) : Value → Option (GF p)
  | .int (.ofNat x) => GF.ofNat? p x
  | _ => none

def point (p : Nat) (x y z t : Value) : Option (Extended (GF p)) := do
  some ⟨← number p x, ← number p y, ← number p z, ← number p t⟩

/-- The affine point, and `t / z`. -/
def affine {p : Nat} [NeZero p] (P : Extended (GF p)) : List Value := Curve.pair P.toAffine ++ [elem (P.t / P.z)]

def group {p l n : Nat} [NeZero p] (name : String) (G : Group p l n) : List Op :=
  List.map (fun ((op, f) : Op) => (s!"second.{name}.{op}", f)) [
  ("constants", fun | [] => some (.int p :: .int l :: G.constants.map elem) | _ => none),
  ("points", fun | [] => some (affine G.identity ++ affine G.generator) | _ => none),
  ("multiple", fun | [k] => do some [.bytes (G.encode (G.mul (← number l k) G.generator))] | _ => none),
  ("next", fun
    | [.bytes x] => do some [.bytes (G.encode (G.add (← G.decode x) G.generator))]
    | _ => none),
  ("recode", fun | [.bytes x] => some [(G.decode x).elim .fail (.bytes <| G.encode ·)] | _ => none),
  ("decode", fun | [.bytes x] => some ((G.decode x).elim [.fail] Curve.extended) | _ => none),
  ("encode", fun | [x, y, z, t] => do some [.bytes (G.encode (← point p x y z t))] | _ => none),
  ("equals", fun
    | [x, y, z, t, x', y', z', t'] => do some [.bits [G.equals (← point p x y z t) (← point p x' y' z' t')]]
    | _ => none),
  ("arithmetic", fun
    | [x, y, z, t, x', y', z', t', j, k] => do
      let (P, Q) := (← point p x y z t, ← point p x' y' z' t')
      let (j, k) := (← number l j, ← number l k)
      some ([G.add P Q, G.sub P Q, G.neg P, G.mul j P, G.multiMul [(j, P), (k, Q)], G.multiMul []].flatMap affine)
    | _ => none),
  ("sqrt", fun
    | [u, v] => do let (b, r) := G.sqrt (← number p u) (← number p v); some [.bits [b], elem r]
    | _ => none),
  ("map", fun | [.bytes x] => do some (affine (G.map (← vector? n x))) | _ => none),
  ("derive", fun | [.bytes x] => do some [.bytes (G.encode (G.derive (← vector? (2 * n) x)))] | _ => none),
  ("decodeScalar", fun | [.bytes x] => do some [(G.decodeScalar (← vector? n x)).elim .fail elem] | _ => none),
  ("encodeScalar", fun | [k] => do some [.bytes (G.encodeScalar (← number l k))] | _ => none),
  ("deriveScalar", fun | [.bytes x] => do some [elem (G.deriveScalar (← vector? 64 x))] | _ => none)]

open Ristretto255 in
def ristretto255 : Group p l 32 :=
  ⟨[D, SQRT_M1, SQRT_AD_MINUS_ONE, INVSQRT_A_MINUS_D, ONE_MINUS_D_SQ, D_MINUS_ONE_SQ], identity, generator,
    add, sub, neg, mul, multiMul, SQRT_RATIO_M1, decode, encode, equals, MAP, derive,
    decodeScalar, encodeScalar, deriveScalar⟩

open Decaf448 in
def decaf448 : Group p l 56 :=
  ⟨[D, ONE_MINUS_D, ONE_MINUS_TWO_D, SQRT_MINUS_D, INVSQRT_MINUS_D], identity, generator,
    add, sub, neg, mul, multiMul, SQRT_RATIO_M1, decode, encode, equals, MAP, derive,
    decodeScalar, encodeScalar, deriveScalar⟩

def ops : List Op := group "ristretto255" ristretto255 ++ group "decaf448" decaf448 ++ [
  ("second.slice", fun
    | [.bytes s, .int (.ofNat a), .int (.ofNat b)] => if h : _ then some [.bytes (slice s a b h)] else some [.fail]
    | _ => none),
  op "second.ct" 2 fun x => [.bits [IS_NEGATIVE x[0], CT_EQ x[0] x[1]], elem (CT_SELECT x[0] true x[1]),
    elem (CT_SELECT x[0] false x[1]), elem (CT_ABS x[0])]]

end Run.Rfc9496Second
