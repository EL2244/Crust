import Run.Curve
import Standards.Rfc7748.Requirements

namespace Run.Rfc7748
open Standards Standards.Rfc7748 Run.Field Run.Curve

def optional {n : Nat} (K : Option (Vector Byte n)) : List Value := [K.elim .fail (.bytes ·)]

def function {n : Nat} (name : String) (X : Vector Byte n → Vector Byte n → Vector Byte n)
    (scalar : Vector Byte n → Nat) (publicKey : Vector Byte n → Vector Byte n)
    (keys : RBG n → Option (Vector Byte n × Vector Byte n))
    (shared : Vector Byte n → Vector Byte n → Option (Vector Byte n)) : List Op := [
  (name, fun
    | [.bytes k, .bytes u] => do some [.bytes (X (← vector? n k) (← vector? n u))]
    | _ => none),
  -- The second type of test vector in 5.2, from any k and u. It gives both values that are left.
  (name ++ "-iterate", fun
    | [.int (.ofNat i), .bytes k, .bytes u] => do
      let (k, u) := Nat.repeat (fun (k, u) => (X k u, k)) i (← vector? n k, ← vector? n u)
      some [.bytes k, .bytes u]
    | [.int (.ofNat i), .bytes k] => do
      let k ← vector? n k
      some [.bytes (Nat.repeat (fun (k, u) => (X k u, k)) i (k, k)).1]
    | _ => none),
  (name ++ "-scalar", fun | [.bytes k] => do some [.int (scalar (← vector? n k))] | _ => none),
  (name ++ "-public", fun | [.bytes a] => do some [.bytes (publicKey (← vector? n a))] | _ => none),
  (name ++ "-keys", fun
    | [.bytes a] => do (keys (some (← vector? n a))).map fun (a, K) => [.bytes a, .bytes K]
    | [.fail] => some [(keys none).elim .fail fun (a, _) => .bytes a]
    | _ => none),
  -- A public key of another length is refused.
  (name ++ "-shared", fun
    | [.bytes a, .bytes K] => do optional ((vector? n K).bind (shared (← vector? n a)))
    | _ => none)]

def map {p : Nat} (name : String) (f : GF p × GF p → GF p × GF p) : Op :=
  (name, fun
    | [.int (.ofNat x), .int (.ofNat y)] => do pair (f (← GF.ofNat? p x, ← GF.ofNat? p y))
    | _ => none)

/-- The parameters in the order of the text, then the multiple of the base point by the argument. -/
def curve {p : Nat} (name : String) (c : GF p) (order cofactor : Nat) (P : GF p × GF p)
    (mul : Nat → List Value) : Op :=
  (name, fun
    | [.int (.ofNat k)] => some ([.int p, elem c, .int order, .int cofactor] ++ pair P ++ mul k)
    | _ => none)

def found {p : Nat} (x : Option (GF p)) : List Value := [x.elim .fail elem]

def ops : List Op :=
  function "X25519" X25519 decodeScalar25519 publicKey25519 keyGeneration25519 sharedSecret25519 ++
  function "X448" X448 decodeScalar448 publicKey448 keyGeneration448 sharedSecret448 ++ [
  curve "curve25519" curve25519.A curve25519.order curve25519.cofactor curve25519.P
    fun k => point (curve25519.mul k curve25519.P),
  curve "edwards25519" edwards25519.d edwards25519.order edwards25519.cofactor edwards25519.P
    fun k => pair (edwards25519.mul k edwards25519.P),
  curve "curve448" curve448.A curve448.order curve448.cofactor curve448.P
    fun k => point (curve448.mul k curve448.P),
  curve "E448" E448.d E448.order E448.cofactor E448.P fun k => pair (E448.mul k E448.P),
  curve "edwards448" edwards448.d edwards448.order edwards448.cofactor edwards448.P
    fun k => pair (edwards448.mul k edwards448.P),
  map "edwards25519-curve25519" edwards25519.toMontgomery, map "curve25519-edwards25519" curve25519.toEdwards,
  map "E448-curve448" E448.toMontgomery, map "curve448-E448" curve448.toE448,
  map "edwards448-curve448" edwards448.toMontgomery, map "curve448-edwards448" curve448.toEdwards448,
  -- The coordinate, and the number that the bytes give without the mask.
  ("decodeUCoordinate", fun
    | [.int 255, .bytes u] => do some [elem (decodeUCoordinate25519 (← vector? _ u)), .int (natOfBytesLE u)]
    | [.int 448, .bytes u] => do some [elem (decodeUCoordinate448 (← vector? _ u)), .int (natOfBytesLE u)]
    | _ => none),
  ("cswap", fun
    | [.int (.ofNat n), .int (.ofNat swap), .int (.ofNat x), .int (.ofNat y)] =>
      let (x, y) := cswapWords swap (.ofNat n x) (.ofNat n y)
      some [.int (mask n swap).toNat, .int x.toNat, .int y.toNat]
    | _ => none),
  ("ladder", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat bits), .int (.ofNat a24), .int (.ofNat k), .int (.ofNat u)] =>
      some [elem (ladder bits (.ofNat (p + 1) a24) k (.ofNat (p + 1) u))]
    | _ => none),
  op "coefficient" 1 fun x => [@truth (PermittedA x[0]) instDecidableAnd, @truth (PermittedD x[0]) instDecidableAnd,
    @truth (PermittedTwistedD x[0]) instDecidableAnd],
  ("recommendedPrimes", fun | [] => some (recommendedPrimes.flatMap fun (level, p) => [.int level, .int p]) | _ => none),
  ("NonCanonical", fun
    | [.int (.ofNat u)] =>
      some [@truth (NonCanonical25519 u) instDecidableAnd, @truth (NonCanonical448 u) instDecidableAnd]
    | _ => none),
  op "orders" 1 fun {p} _ x => [.int (curveOrder x[0]), .int (twistOrder x[0]), .int (trace p (curveOrder x[0]))],
  ("Requirement1", fun
    | [.int (.ofNat p), .int (.ofNat n)] => some [@truth (Requirement1 p n) instDecidableAnd]
    | _ => none),
  ("HasCofactor", fun | [.int (.ofNat n), .int (.ofNat h)] => some [truth (HasCofactor n h)] | _ => none),
  ("Suitable", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat h), .int (.ofNat h'), .int (.ofNat A)] =>
      do some [truth (Suitable h h' (← GF.ofNat? (p + 1) A))]
    | _ => none),
  ("find1Mod4", fun | [.int (.ofNat (p + 1))] => if h : _ then found (find1Mod4 (p + 1) h) else none | _ => none),
  ("find3Mod4", fun | [.int (.ofNat (p + 1))] => if h : _ then found (find3Mod4 (p + 1) h) else none | _ => none),
  ("findBasepoint", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat A), .int (.ofNat n)] => do found (findBasepoint (← GF.ofNat? (p + 1) A) n)
    | _ => none)]

end Run.Rfc7748
