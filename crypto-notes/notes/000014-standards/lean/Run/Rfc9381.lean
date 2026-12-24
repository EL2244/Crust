import Run.Domain
import Run.Rfc8017
import Run.Rfc9380
import Standards.Rfc9381

/-! An operation `name-S` runs in the ciphersuite `S`. The suites `RSA-H` and `small-H` have the hash function `H`,
take their other options from the first arguments, and use the optional salt. Points are written as their strings. -/
namespace Run.Rfc9381
open Standards Standards.Rfc9381 Run.Rfc8017

abbrev Result := Option (List Value)

def rsa : List (String × (RSAFDHVRF → List Value → Result)) := [
  ("prove", fun S => fun
    | .bytes alpha :: .bytes salt :: key => do
      let K ← privateKey key
      if h : _ then some [octets (RSAFDHVRF_prove S K alpha salt h)] else none
    | _ => none),
  ("beta", fun S => fun
    | .bytes alpha :: .bytes salt :: key => do
      let K ← privateKey key
      if h : _ then some [octets (RSAFDHVRF_hash S K alpha salt h)] else none
    | _ => none),
  ("level", fun S => fun | [.int (.ofNat k)] => some [.int (S.collisionLevel k)] | _ => none),
  ("hash", fun S => fun
    | [.bytes pi] => if h : _ then some [.bytes (RSAFDHVRF_proof_to_hash S (first pi.length pi) h)] else none
    | _ => none),
  ("verify", fun S => fun
    | .bytes alpha :: .bytes salt :: .bytes pi :: key => do
      let P ← publicKey key
      if h : _ then some [octets (RSAFDHVRF_verify S P alpha (← vector? _ pi) salt h)] else none
    | _ => none)]

/-- The empty salt is refused. -/
def anyRSA (f : RSAFDHVRF → List Value → Result) (H : Hash) : List Value → Result
  | .bytes suite :: args =>
    if h : _ then f ⟨H, suite, fun _ salt => if salt = [] then none else salt, h⟩ args else some [.fail]
  | _ => none

structure Suite extends ECVRF where
  key : Value → Option SK
  interpret : Vector Byte Hash.L → Option Point

def points (S : Suite) (args : List Value) (f : List S.Point → Result) : Result :=
  (args.mapM fun | Value.bytes s => S.string_to_point s | _ => none).bind f

def Suite.show (S : Suite) (P : Option S.Point) : Value := P.elim .fail fun P => .bytes (S.point_to_string P)

abbrev Suite.salted (S : Suite) : ECVRF := { S.toECVRF with encode_to_curve_salt _ salt := salt }

def ec : List (String × (Suite → List Value → Result)) := [
  ("options", fun S => fun
    | [] => some (.bytes S.suite_string :: S.show S.B :: S.show S.identity ::
      [S.fLen, S.ptLen, S.q, S.qLen, S.cLen, S.cofactor, S.Hash.L].map fun n : Nat => .int n)
    | _ => none),
  ("levels", fun S => fun
    | [] => some [.int S.uniquenessLevel, .int S.collisionLevel, .int S.selectiveBound]
    | _ => none),
  ("convert", fun S => fun
    | [.int (.ofNat a), .int (.ofNat len), .bytes s] =>
      some [octets (S.int_to_string a len), .int (S.string_to_int s), S.show (S.string_to_point s)]
    | _ => none),
  ("keys", fun S => fun | [SK] => do let SK ← S.key SK; some [.int (S.x SK), .bytes (S.PK_string SK)] | _ => none),
  ("group", fun S => fun
    | .int (.ofNat k) :: args => points S args fun | [P, Q] => some [S.show (k * P), S.show (P - Q)] | _ => none
    | _ => none),
  ("encode", fun S => fun
    | [.bytes salt, .bytes alpha] => some [S.show (S.ECVRF_encode_to_curve salt alpha)]
    | _ => none),
  -- The loop of 5.4.1.1, entered with this counter, and stopped after it.
  ("try", fun S => fun
    | [.bytes salt, .bytes alpha, .int (.ofNat ctr)] =>
      let S' : Options := { S with
        int_to_string a len := if a = ctr then S.int_to_string a len else none
        too_large a len h := by simp [S.too_large a len h] }
      some [S.show (ECVRF_encode_to_curve_try_and_increment.while S' S.interpret salt alpha ctr none)]
    | _ => none),
  ("DST", fun S => fun | [.bytes ID] => some [.bytes (DST S.toOptions ID)] | _ => none),
  ("nonce", fun S => fun
    | [SK, .bytes s] => do if h : _ then some [.int (← S.ECVRF_nonce_generation (← S.key SK) s h)] else none
    | _ => none),
  ("nonce6979", fun S => fun
    | [.int (.ofNat x), .bytes s] =>
      if hx : _ then
        if h : _ then do some [.int (← ECVRF_nonce_generation_RFC6979 S.toOptions ⟨x, hx⟩ s h).val] else some [.fail]
      else none
    | _ => none),
  ("nonce8032", fun S => fun
    | [.bytes SK, .bytes s] =>
      some [if h : _ then .int (ECVRF_nonce_generation_RFC8032 S.toOptions SK s h) else .fail]
    | _ => none),
  -- The value of k_string, which a large enough `q` leaves as it is.
  ("k_string", fun S => fun
    | [.bytes SK, .bytes s] =>
      let S' : Options := { S with q := 256 ^ S.Hash.L, nonzero := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩ }
      if h : _ then some [.int (ECVRF_nonce_generation_RFC8032 S' SK s h)] else none
    | _ => none),
  ("challenge", fun S args => points S args fun
    | [P1, P2, P3, P4, P5] => some [.int (ECVRF_challenge_generation S.toOptions P1 P2 P3 P4 P5)]
    | _ => none),
  ("decode", fun S => fun
    | [.bytes pi] => do
      some ((ECVRF_decode_proof S.toOptions (← vector? _ pi)).elim [.fail] fun (Gamma, c, s) =>
        [S.show Gamma, .int c, .int s])
    | _ => none),
  ("validate", fun S args => points S args fun | [Y] => some [bool (ECVRF_validate_key S.toOptions Y)] | _ => none),
  ("prove", fun S => fun
    | [SK, .bytes alpha, .bytes salt] => do some [octets (← ECVRF_prove S.toECVRF (← S.key SK) alpha salt)]
    | _ => none),
  ("beta", fun S => fun
    | [SK, .bytes alpha, .bytes salt] => do some [octets (← ECVRF_hash S.toECVRF (← S.key SK) alpha salt)]
    | _ => none),
  ("hash", fun S => fun | [.bytes pi] => do some [octets (ECVRF_proof_to_hash S.toECVRF (← vector? _ pi))] | _ => none),
  -- The first and the last part of a proof.
  ("ends", fun S => fun
    | [SK, .bytes alpha] => do
      let (Gamma, _, s) ← ECVRF_decode_proof S.toOptions (← (← ECVRF_prove S.toECVRF (← S.key SK) alpha))
      some [S.show Gamma, .int s]
    | _ => none),
  -- With the optional salt in place of the salt of the suite.
  ("salted-prove", fun S => fun
    | [SK, .bytes alpha, .bytes salt] => do some [octets (← ECVRF_prove S.salted (← S.key SK) alpha salt)]
    | _ => none),
  ("salted-verify", fun S => fun
    | [.bytes PK, .bytes alpha, .bytes pi, .bytes salt] => do
      some [octets (ECVRF_verify S.salted PK alpha (← vector? _ pi) true salt)]
    | _ => none),
  -- With validate_key and without, or with it only.
  ("verify", fun S => fun
    | [.bytes PK, .bytes alpha, .bytes pi] => do
      some [octets (ECVRF_verify S.toECVRF PK alpha (← vector? _ pi) true)]
    | [.bytes PK, .bytes alpha, .bytes pi, .bytes salt] => do
      let pi ← vector? _ pi
      some ([true, false].map fun b => octets (ECVRF_verify S.toECVRF PK alpha pi b salt))
    | _ => none)]

def p256 (S : ECVRF) (e : S.SK = Sec1.Interval Sp800186.P256.n := by rfl)
    (interpret : Vector Byte S.Hash.L → Option S.Point := by exact P256_SHA256.interpret_hash_value_as_a_point) : Suite :=
  { S with
    key | .int (.ofNat x) => if h : _ then some (e ▸ ⟨x, h⟩) else none | _ => none
    interpret }

def ed25519 (S : ECVRF) (e : S.SK = Vector Byte 32 := by rfl)
    (interpret : Vector Byte S.Hash.L → Option S.Point := by exact EDWARDS25519_SHA512.interpret_hash_value_as_a_point) : Suite :=
  { S with
    key | .bytes x => e ▸ vector? 32 x | _ => none
    interpret }

/-- Any Weierstrass curve. The secret key is the secret scalar, and the nonce is the value of its octets. -/
def small (f : Suite → List Value → Result) (H : Hash) (args : List Value) : Result := do
  let (⟨K, D⟩, .bytes suite :: .int (.ofNat cLen) :: args) ← Domain.domain args | none
  if h : _ ∧ Sec1.mlen K ≤ H.L then
    let S : Options := {
      Point := Point K, identity := none, add := D.add, neg := Curve.neg, mul := D.mul, fLen := Sec1.mlen K
      ptLen := Sec1.mlen K + 1, q := D.n, cLen, cofactor := D.h, B := D.G, Hash := H, suite_string := suite
      int_to_string := Rfc8017.I2OSP, string_to_int := Rfc8017.OS2IP
      point_to_string := Sec1.pointToOctets true, string_to_point := Sec1.octetsToPoint D.toCurve
      sizes := h.1, too_large := by simp +contextual [Rfc8017.I2OSP]
      short := by rintro (_ | _) <;> simp [Sec1.pointToOctets] }
    let interpret s := S.string_to_point (0x02 :: s.toList.take S.fLen)
    f { S with
      ECVRF_encode_to_curve := (ECVRF_encode_to_curve_try_and_increment S interpret · · h.2)
      SK := Nat, x := id, encode_to_curve_salt _ salt := salt
      ECVRF_nonce_generation x s _ := some ((x + natOfBytesLE s) mod D.n)
      key | .int (.ofNat x) => x | _ => none
      interpret } args
  else some [.fail]

def inRSA (name : String) (f : RSAFDHVRF → List Value → Result) : List Op :=
  Rfc2104.family (name ++ "-RSA") (anyRSA f) ++ [(name ++ "-RSA-FDH-VRF-SHA256", f RSA_FDH_VRF_SHA256),
    (name ++ "-RSA-FDH-VRF-SHA384", f RSA_FDH_VRF_SHA384), (name ++ "-RSA-FDH-VRF-SHA512", f RSA_FDH_VRF_SHA512)]

def inEC (name : String) (f : Suite → List Value → Result) : List Op :=
  Rfc2104.family (name ++ "-small") (small f) ++ [
    (name ++ "-ECVRF-P256-SHA256-TAI", f (p256 ECVRF_P256_SHA256_TAI)),
    (name ++ "-ECVRF-P256-SHA256-SSWU", f (p256 ECVRF_P256_SHA256_SSWU)),
    (name ++ "-ECVRF-EDWARDS25519-SHA512-TAI", f (ed25519 ECVRF_EDWARDS25519_SHA512_TAI)),
    (name ++ "-ECVRF-EDWARDS25519-SHA512-ELL2", f (ed25519 ECVRF_EDWARDS25519_SHA512_ELL2))]

def ops : List Op := rsa.flatMap (Function.uncurry inRSA) ++ ec.flatMap (Function.uncurry inEC) ++ Rfc9380.ops ++ [
  -- A proof is valid if it begins with the input, and its hash is the rest.
  ("breaks", fun
    | [.bytes alpha1, .bytes alpha2, .bytes pi1, .bytes pi2] =>
      let verify (alpha pi : Bytes) := if alpha <+: pi then some (pi.drop alpha.length) else none
      some [@bool (BreaksUniqueness verify alpha1 pi1 pi2) (by unfold BreaksUniqueness; infer_instance),
        @bool (BreaksCollisionResistance verify alpha1 alpha2 pi1 pi2)
          (by unfold BreaksCollisionResistance; infer_instance)]
    | _ => none),
  ("fullLevel", fun
    | [.int (.ofNat s), .int (.ofNat n)] => some [if h : _ then .int (fullLevel s n h) else .fail]
    | _ => none),
  ("RecommendedSuiteStrings", fun x => do
    let x ← x.mapM fun | .bytes x => some x | _ => none
    some [@bool (RecommendedSuiteStrings x) (by unfold RecommendedSuiteStrings; infer_instance)]),
  ("RecommendedSuiteString", fun
    | [.bytes used, .bytes s] => some [@bool (RecommendedSuiteString used s) (by unfold RecommendedSuiteString; infer_instance)]
    | _ => none),
  -- The first 32 octets of the output.
  ("beta-TAI-32", fun
    | [.bytes SK, .bytes alpha] => do
      some [(← ECVRF_hash ECVRF_EDWARDS25519_SHA512_TAI (← vector? 32 SK) alpha).elim .fail (.bytes <| ·.toList.take 32)]
    | _ => none),
  ("verify-TAI-32", fun
    | [.bytes PK, .bytes alpha, .bytes pi] => do
      some [(ECVRF_verify ECVRF_EDWARDS25519_SHA512_TAI PK alpha (← vector? _ pi) true).elim .fail (.bytes <| ·.toList.take 32)]
    | _ => none),
  -- The second algorithm of 5.4.5 on a string, and on the point if the string encodes one.
  ("validate-list", fun
    | [.bytes s] => do
      let s ← vector? 32 s
      some [bool (edwards25519.validate_string s),
        (Rfc8032.Ed25519.decode s).elim .fail (bool <| edwards25519.ECVRF_validate_key ·)]
    | _ => none)]

end Run.Rfc9381
