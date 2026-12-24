import Run.Value
import Standards.Rfc9380Second

/-! A field element is written as its entries, and the identity of a Weierstrass or Montgomery curve as `fail`. An
abort is a negative number. The operations for any field begin with `p` and `n`, for `GF(p)` if `n = 0` and
otherwise for `GF(p^2)` with `I^2 = n`. -/
namespace Run.Rfc9380Second
open Standards Standards.Rfc9380Second Entries

variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [Entries F]

def elem (x : F) : List Value := (List.finRange (m F)).map fun i => .int (entry x i).val
def pair (P : F × F) : List Value := elem P.1 ++ elem P.2
def triple (P : F × F × F) : List Value := elem P.1 ++ pair P.2
def option (P : Option (F × F)) : List Value := P.elim [.fail] pair
def ratios (R : Ratios F) : List Value := [R.xn, R.xd, R.yn, R.yd].flatMap elem
def flagged (r : Bool × F) : List Value := .bits [r.1] :: elem r.2
def truth (c : Prop) [Decidable c] : List Value := [.bits [decide c]]
def point : (E : Curve F) → E.Point → List Value
  | .weierstrass .. | .montgomery .. => option
  | .edwards .. => pair

def result {α : Type} (f : α → List Value) : Except Abort α → List Value
  | .ok a => f a
  | .error .outputTooLong => [.int (-1)]
  | .error .tagTooLong => [.int (-2)]
  | .error .inputTooLong => [.int (-3)]
def bytes {n : Nat} : Except Abort (Vector Byte n) → List Value := result fun v => [.bytes v]

def elements (F : Type) [Entries F] (n : Nat) (args : List Value) : Option (Vector F n) := do
  let xs ← vector? (n * m F) (← args.mapM fun | .int (.ofNat x) => GF.ofNat? (p F) x | _ => none)
  some (.ofFn fun i => element fun j => xs[j.val + i.val * m F]'(by have := offset_le (L := 1) i j; omega))

def op (name : String) (n : Nat) (f : Vector F n → List Value) : Op := (name, fun args => f <$> elements F n args)

def tag (DST : Bytes) : Option Tag := if h : DST ≠ [] then some ⟨DST, h⟩ else none

instance {id : SuiteId} : Decidable id.Valid := by unfold SuiteId.Valid; infer_instance
instance {S : Suite F} : Decidable S.Lengths := by unfold Suite.Lengths; split <;> infer_instance
instance {A B Z : F} : Decidable (SvdwCriteria A B Z) := by unfold SvdwCriteria; infer_instance

/-- `other` lists the procedures of the appendices that compute the mapping of the suite, and `map` says which of them agree. -/
def suite (S : Suite F) (Z : F) (other : List (F → List Value)) : List Op :=
  let sqrt := tonelliShanks Z
  List.map (fun ((op, f) : Op) => (s!"second.{S.name}.{op}", f)) <|
    [Encoding.nonuniform, .uniform].flatMap (fun e => ([
      (e.id, fun | [.bytes DST, .bytes msg] => do some (result (point _) (S.encode sqrt e (← tag DST) msg)) | _ => none),
      (e.id ++ ".u", fun
        | [.bytes DST, .bytes msg] => do some (result (·.toList.flatMap elem) (S.hash (← tag DST) msg e.count))
        | _ => none),
      (e.id ++ ".id", fun | [] => some (Value.bytes (S.id e).bytes :: truth (S.id e).Valid ++ truth S.Lengths) | _ => none)] : List Op)) ++
    [op (F := F) "map" 1 fun u => let Q := point _ (S.f.map sqrt u[0]); Q ++ [.bits (other.map (· u[0] == Q))],
     op (F := F) "map-clear" 1 fun u => point _ (S.clearCofactor (S.f.map sqrt u[0]))]

/-- F.2 followed by the isogeny, if there is one. -/
def straight (ratio : F → F → F → Bool × F) : {E : Curve F} → Mapping E → F → List Value
  | .weierstrass A B, .sswu Z, u => pair (sswuStraight (ratio Z) A B Z u)
  | _, .sswuIsogenous Z A B φ, u => option (φ.map (some (sswuStraight (ratio Z) A B Z u)))
  | _, _, _ => []

def sswu3 (S : Suite F) (Z : F) : List Op :=
  suite S Z [straight sqrtRatio S.f, straight (fun Z => sqrtRatio3mod4 (sqrt3mod4 (-Z))) S.f]

def isogeny (name : String) (φ : Isogeny F) : Op := op s!"second.{name}.iso" 2 fun x => option (φ.map (some (x[0], x[1])))

def all (F : Type) [Entries F] : List F :=
  (List.range (q F)).map fun n => element fun j => .ofNat _ (n / p F ^ j.val)

/-- Whether the candidate with the number `n` is the first that passes. -/
def firstAt (test : F → Bool) (start : F) (n : Nat) : List Value :=
  .bits [test (candidate start n) && (List.range n).all fun k => !test (candidate start k)] :: elem (candidate start n)

/-- The first argument is a non-square, which is also the `Z` of the mappings that need one. -/
def field : List Op := [
  op (F := F) "basic" 2 fun x => [x[0] + x[1], x[0] - x[1], x[0] * x[1], x[0] / x[1], -x[0], inv0 x[0], x[0] ^ 5].flatMap elem ++
    [.bits [isSquare x[0], sgn0 x[0]], .int (q F), .int (twos (q F - 1)), .int (oddPart F)],
  op (F := F) "sqrt" 2 fun x => elem (signed false (tonelliShanks x[0] x[1])),
  op (F := F) "sqrt3" 1 fun x => elem (signed false (sqrt3mod4 x[0])),
  op (F := F) "sqrt5" 2 fun x => elem (signed false (sqrt5mod8 x[0] x[1])),
  op (F := F) "sqrt9" 4 fun x => elem (signed false (sqrt9mod16 x[0] x[1] x[2] x[3])),
  op (F := F) "ratio" 3 fun x => flagged ((sqrtRatio x[0] x[1] x[2]).map id (signed false)),
  op (F := F) "ratio3" 3 fun x => flagged ((sqrtRatio3mod4 x[0] x[1] x[2]).map id (signed false)),
  op (F := F) "ratio5" 5 fun x => flagged ((sqrtRatio5mod8 x[0] x[1] x[2] x[3] x[4]).map id (signed false)),
  op (F := F) "svdw" 6 fun x =>
    point _ ((Mapping.svdw (A := x[1]) (B := x[2]) x[3]).map (tonelliShanks x[0]) x[5]) ++
      pair (svdwStraight (tonelliShanks x[0]) x[1] x[2] x[3] x[4] x[5]),
  op (F := F) "sswu" 4 fun x => pair (sswu (tonelliShanks x[0]) x[1] x[2] x[0] x[3]),
  op (F := F) "sswuStraight" 4 fun x => pair (sswuStraight (sqrtRatio x[0]) x[1] x[2] x[0] x[3]),
  op (F := F) "ell2" 4 fun x => pair (elligator2 (tonelliShanks x[0]) x[1] x[2] x[0] x[3]) ++
    pair (elligator2Straight (tonelliShanks x[0]) x[1] x[2] x[0] x[3]),
  op (F := F) "ell3" 3 fun x => ratios (elligator2_3mod4 x[0] x[1] x[2]),
  op (F := F) "ell3one" 2 fun x => ratios (elligator2Curve448 x[0] x[1]),
  op (F := F) "ell5" 4 fun x => ratios (elligator2_5mod8 x[0] x[1] x[2] x[3]),
  op (F := F) "ell5one" 3 fun x => ratios (elligator2Curve25519 x[0] x[1] x[2]),
  op (F := F) "rational" 4 fun x =>
    let P := (x[2], x[3])
    [montgomeryOfEdwards x[0] x[1], edwardsOfMontgomery x[0] x[1], montyToEdw P, (birational 1 P).edwards,
      weierstrassOfMontgomery x[0] x[1], montyToWeierstrass x[0] x[1] P, weierstrassToMonty x[0] x[1] P,
      (fourIsogeny P).edwards].flatMap pair ++ option (edwToMonty P),
  op (F := F) "projective" 4 fun x =>
    let R : Ratios F := ⟨x[0], x[1], x[2], x[3]⟩
    triple R.homogeneous ++ triple R.jacobian ++ triple (projectiveOfAffine (x[0], x[1])) ++
      [R.affine, affineOfHomogeneous R.homogeneous, affineOfJacobian R.jacobian].flatMap pair,
  ("findSvdw", fun
    | .int (.ofNat n) :: x => do let x ← elements F 3 x; some (firstAt (SvdwCriteria x[1] x[2] ·) x[0] n)
    | _ => none),
  ("findSswu", fun
    | .int (.ofNat n) :: x => do
      let x ← elements F 3 x
      let (A, B) := (x[1], x[2])
      some (firstAt (fun Z => ¬isSquare Z ∧ Z ≠ -1 ∧ (∀ x ∈ all F, g A B x ≠ Z) ∧ isSquare (g A B (B / (Z * A)))) x[0] n)
    | _ => none),
  ("findEll2", fun | .int (.ofNat n) :: x => do some (firstAt (fun Z : F => !isSquare Z) (← elements F 1 x)[0] n) | _ => none)]

def anyField : List Op :=
  (field (F := GF 1)).map fun (name, _) => ("second." ++ name, fun
    | .int (.ofNat (p + 1)) :: .int (.ofNat 0) :: args => do (← (field (F := GF (p + 1))).lookup name) args
    | .int (.ofNat (p + 1)) :: .int (.ofNat n) :: args => do
      (← (field (F := Quadratic (GF.ofNat (p + 1) n))).lookup name) args
    | _ => none)

def expanders : List Expander := [.xmd "SHA-256" Fips180.SHA256.bytes, .xmd "SHA-384" Fips180.SHA384.bytes,
  .xmd "SHA-512" Fips180.SHA512.bytes, .xof "SHAKE128" SHAKE128, .xof "SHAKE256" SHAKE256,
  -- A hash function with a limit that a vector can reach.
  .xmd "short" ⟨64, 32, 400, fun M h => Fips180.SHA256.bytes M (Nat.lt_trans h (by decide)), by decide⟩]

def printed : Expander → Expand
  | .xmd _ H => expandXmd H
  | .xof _ H => expandXof H

def expander (X : Expander) : List Op :=
  List.map (fun ((op, f) : Op) => (s!"second.{X.id}.{op}", f)) [
  ("expand", fun
    | [.int (.ofNat k), .bytes msg, .bytes DST, .int (.ofNat len)] => some (bytes (X.expand k msg DST len))
    | _ => none),
  ("printed", fun | [.bytes msg, .bytes DST, .int (.ofNat len)] => some (bytes (printed X msg DST len)) | _ => none),
  ("steps", fun
    | [.int (.ofNat k), .bytes msg, .bytes long, .int (.ofNat len)] => do
      let DST ← (X.short k long).toOption
      if h : len < 2 ^ 16 ∧ DST.length < 2 ^ 8 then
        some ([.bytes (tagged DST), .bytes (match X with
          | .xmd _ H => xmdInput H.B msg DST len
          | .xof .. => xofInput msg DST len)] ++ bytes (X.expand k msg long len))
      else none
    | _ => none),
  ("field", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat L), .bytes msg, .bytes DST, .int (.ofNat count)] =>
      some (result (·.toList.flatMap elem) (hashToField (GF (p + 1)) L (printed X) DST msg count) ++
        result (·.toList.flatMap elem) (hashToField (Quadratic (-1 : GF (p + 1))) L (printed X) DST msg count))
    | _ => none),
  ("ristretto255", fun
    | [.bytes msg, .bytes DST, .bytes k] => open Rfc9496.ristretto255 in do
      let k := scalarOfUniform (← vector? 64 (k ++ .replicate 32 0))
      some (bytes ((hashToRistretto255 (printed X) (← tag DST) msg).map fun P => Encode (mul k P)))
    | _ => none),
  ("decaf448", fun
    | [.bytes msg, .bytes DST, .bytes k] => open Rfc9496.decaf448 in do
      let k := scalarOfUniform (← vector? 64 (k ++ .replicate 8 0))
      some (bytes ((hashToDecaf448 (printed X) (← tag DST) msg).map fun P => Encode (mul k P)))
    | _ => none),
  ("ids", fun | [] => some [.bytes (ristretto255Id X).bytes, .bytes (decaf448Id X).bytes] | _ => none),
  ("Hro", fun
    | [.bytes ext, .bytes msg] => match X with
      | .xmd _ H => some (bytes (Hro H ext msg))
      | .xof .. => none
    | _ => none)]

def string (x : Bytes) : String := .ofList (x.map fun b => .ofNat b.toNat)

def ops : List Op :=
  let i : Rfc7748.F25519 := 2 ^ ((Rfc7748.p25519 - 1) / 4)
  let affine {F} [Div F] [Entries F] (f : F → Ratios F) (u : F) := pair (f u).affine
  sswu3 P256 (-10) ++ sswu3 P384 (-12) ++ sswu3 P521 (-4) ++ sswu3 secp256k1 (-11) ++ sswu3 BLS12381G1 11 ++
  suite BLS12381G2 ⟨-2, -1⟩ [straight sqrtRatio BLS12381G2.f] ++
  suite curve25519 2 [affine (elligator2Curve25519 i 486662), affine (elligator2_5mod8 i 486662 1)] ++
  suite edwards25519 2 [affine (elligator2Edwards25519 i (signed false (sqrt5mod8 i (-486664))) 486662)] ++
  suite curve448 (-1) [affine (elligator2Curve448 156326), affine (elligator2_3mod4 156326 1)] ++
  suite edwards448 (-1) [affine (elligator2Edwards448 156326)] ++
  anyField ++ expanders.flatMap expander ++ [
  isogeny "secp256k1" isogenySecp256k1, isogeny "BLS12381G1" isogenyG1, isogeny "BLS12381G2" isogenyG2,
  op (F := Fp2) "second.clear" 2 fun x =>
    option (clearCofactorG2 (some (x[0], x[1]))) ++ option (BLS12381G2.clearCofactor (some (x[0], x[1]))),
  op (F := Fp2) "second.clearSum" 4 fun x =>
    option (clearCofactorG2 (BLS12381G2.E.add (some (x[0], x[1])) (some (x[2], x[3])))),
  op (F := Fp2) "second.identity" 0 fun _ => option (clearCofactorG2 none) ++ option (isogenyG2.map none),
  op (F := Fp2) "second.psi" 4 fun x =>
    let R : Ratios Fp2 := ⟨x[0], x[1], x[2], x[3]⟩
    ratios (psi R) ++ ratios (psi2 R) ++ ratios (psi (psi R)),
  ("second.quadratic", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat n), .int (.ofNat a), .int (.ofNat b)] =>
      let x : Quadratic (GF.ofNat (p + 1) n) := ⟨.ofNat _ a, .ofNat _ b⟩
      some [.bits [isSquareQuadratic x, sgn0Quadratic x, sgn0Prime x.a]]
    | _ => none),
  ("second.lengths", fun
    | [.int (.ofNat p), .int (.ofNat k)] => some [.int (ceilLog2 p), .int (elementLength p k), .int (securityLevel p)]
    | _ => none),
  ("second.substr", fun
    | [.bytes s, .int (.ofNat a), .int (.ofNat n)] => if h : _ then some [.bytes (substr s a n h)] else none
    | _ => none),
  ("second.separated", fun
    | [.bytes ext, .bytes msg] => some [.bytes (Hso id ext msg), .bytes (Hps id ext msg), .bytes (Hpo id ext msg)]
    | _ => none),
  ("second.id", fun
    | [.bytes c, .bytes h, .bytes m, .bytes e] =>
      let id : SuiteId := ⟨string c, string h, string m, string e⟩
      some (.bytes id.bytes :: truth id.Valid)
    | _ => none)]

end Run.Rfc9380Second
