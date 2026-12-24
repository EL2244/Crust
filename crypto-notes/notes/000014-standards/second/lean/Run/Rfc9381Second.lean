import Run.Value
import Standards.Rfc9381Second

/-! A suite is given by its octet. A refusal gives `fail`, and in `why` its number. -/
namespace Run.Rfc9381Second
open Standards Standards.Rfc9381Second

def result {n : Nat} : Result (Vector Byte n) → Value
  | .ok x => .bytes x
  | .error _ => .fail

def why {α : Type} : Result α → Value
  | .ok _ => .int (-1)
  | .error e => .int e.ctorIdx

def positive : Value → Option Rfc8017.Positive
  | .int (.ofNat (n + 1)) => some ⟨n + 1, by omega⟩
  | _ => none

def endian : Value → Option Endian
  | .int 0 => some .big
  | .int 1 => some .little
  | _ => none

/-- Proof, output and verification under a secret key. -/
def whole (V : VRF) (SK : V.SK) (alpha : Bytes) : Option (List Value) := do
  match ← V.prove SK alpha with
  | .ok pi => some [.bytes pi, result (← V.hash SK alpha), result (V.verify (V.publicKey SK) alpha pi)]
  | .error _ => some [.fail]

def rsa : Value → Option RSA.Suite
  | .int 1 => some RSA.SHA256
  | .int 2 => some RSA.SHA384
  | .int 3 => some RSA.SHA512
  | _ => none

def rsaKey (n e : Value) : Option RSA.Public := do
  let P : Rfc8017.PublicKey := ⟨← positive n, ← positive e⟩
  if h : size P.n < 2 ^ 32 then some ⟨P, h⟩ else none

/-- The operations of one ECVRF suite. -/
def ec {E : Type} [Zero E] [Sub E] [SMul Nat E] [DecidableEq E] (S : EC.Suite E) (secret : Bytes → Option S.SK) :
    String → List Value → Option (List Value)
  | "key", [.bytes SK] => do let SK ← secret SK; some [.int (S.scalar SK), .bytes (S.publicKey SK)]
  | "point", [.bytes salt, .bytes alpha] =>
    some [match S.encodeToCurve salt alpha with | .ok H => .bytes (S.encode H) | .error _ => .fail]
  | "nonce", [.bytes SK, .bytes H] => do
    let H ← S.decode H
    let k := (← S.nonce (← secret SK) (S.encode H)).val
    some [.int k, .bytes (S.encode (k • S.B)), .bytes (S.encode (k • H))]
  | "challenge", [.bytes Y, .bytes H, .bytes Gamma, .bytes U, .bytes V] => do
    some [.int (S.challenge ⟨← S.decode Y, ← S.decode H, ← S.decode Gamma⟩ (← S.decode U) (← S.decode V)).val]
  | "whole", [.bytes SK, .bytes alpha] => do whole (S.vrf true) (← secret SK) alpha
  | "salted", [.bytes salt, .bytes SK, .bytes alpha] => do
    whole ({S with salt := fun _ => salt}.vrf true) (← secret SK) alpha
  | "hash", [.bytes pi] => some [result (S.proofToHash pi), why (S.proofToHash pi)]
  | "verify", [.bits [validate], .bytes PK, .bytes alpha, .bytes pi] =>
    let r := (S.vrf validate).verify PK alpha pi
    some [result r, why r]
  | "weak", [.bytes PK] => do some [.bits [decide (S.Weak (← S.decode PK))]]
  | _, _ => none

def scalar (SK : Bytes) : Option (Sec1.Interval Sp800186.P256.n) :=
  if h : _ then some ⟨natOfBytesBE SK, h⟩ else none

def suite (op : String) : List Value → Option (List Value)
  | .int 1 :: args => ec EC.P256.TAI scalar op args
  | .int 2 :: args => ec EC.P256.SSWU scalar op args
  | .int 3 :: args => ec EC.Edwards25519.TAI (vector? 32) op args
  | .int 4 :: args => ec EC.Edwards25519.ELL2 (vector? 32) op args
  | _ => none

/-- The counter at which try-and-increment succeeds. -/
def counter {E : Type} [Zero E] [SMul Nat E] [DecidableEq E] (O : EC.Options E)
    (interpret : Vector Byte O.Hash.L → Option E) (salted : Bytes) : Option (List Value) :=
  if h : _ then some [((List.finRange 256).find? (O.attempt interpret salted h · |>.isSome)).elim .fail (.int ·.val)]
  else none

instance (y) : Decidable (EC.Edwards25519.Listed y) := by unfold EC.Edwards25519.Listed; infer_instance

def ops : List Op := ["key", "point", "nonce", "challenge", "whole", "salted", "hash", "verify", "weak"].map
  (fun op => (op, suite op)) ++ [
  ("size", fun | [.int (.ofNat n)] => some [.int (size n)] | _ => none),
  ("number", fun
    | [o, .bytes X] => do
      let a := (← endian o).number (first X.length X)
      some [.int a.val, .bytes ((← endian o).string a)]
    | _ => none),
  ("rsa-salt", fun | [n, e] => do some [.bytes (RSA.salt (← rsaKey n e).n)] | _ => none),
  ("rsa-EM", fun | [S, n, e, .bytes alpha] => do some [result ((← rsa S).EM (← rsaKey n e).n alpha)] | _ => none),
  ("rsa-whole", fun
    | [S, n, e, d, .bytes alpha] => do
      let S ← rsa S
      whole S.vrf ⟨.first (← positive n) (← positive d), ← rsaKey n e⟩ alpha
    | [S, n, e, p, q, dP, dQ, qInv, .bytes alpha] => do
      whole (← rsa S).vrf
        ⟨.second ⟨← positive p, ← positive q, ← positive dP, ← positive dQ, ← positive qInv, []⟩, ← rsaKey n e⟩ alpha
    | _ => none),
  ("rsa-salted", fun
    | [S, .bytes salt, n, e, d, .bytes alpha] => do
      let S : RSA.Suite := {← rsa S with salt := fun _ => salt}
      whole S.vrf ⟨.first (← positive n) (← positive d), ← rsaKey n e⟩ alpha
    | _ => none),
  ("rsa-verify", fun
    | [S, n, e, .bytes alpha, .bytes pi] => do
      let r := (← rsa S).vrf.verify (← rsaKey n e) alpha pi
      some [result r, why r]
    | _ => none),
  ("counter", fun
    | [.int 1, .bytes salted] => counter (EC.P256.options 1) EC.P256.interpret salted
    | [.int 3, .bytes salted] => counter (EC.Edwards25519.options 3) EC.Edwards25519.interpret salted
    | _ => none),
  -- Try-and-increment with an interpretation that accepts one first octet only, and so often fails.
  ("rare", fun
    | [.bytes [b], .bytes salt, .bytes alpha] =>
      some [why ((EC.P256.options 1).tryAndIncrement (fun s => if s[0] = b then some (some Sp800186.P256.G) else some 0)
        salt alpha)]
    | _ => none),
  ("uniform", fun
    | [.int 2, .bytes m] => let T := Rfc9380.P256_XMD_SHA256_SSWU_NU
      some [(T.expand_message m (EC.P256.SSWU.DST T.ID) 48).elim .fail (.bytes ·)]
    | [.int 4, .bytes m] => let T := Rfc9380.edwards25519_XMD_SHA512_ELL2_NU
      some [(T.expand_message m (EC.Edwards25519.ELL2.DST T.ID) 48).elim .fail (.bytes ·)]
    | _ => none),
  ("kString", fun
    | [.bytes [id], .bytes SK, .bytes H] => do
      if h : _ then some [.bytes ((EC.Edwards25519.options id).kString (← vector? 32 SK) ⟨H, h⟩ (Nat.le_refl 64))]
      else none
    | _ => none),
  ("listed", fun | [.bytes y] => do some [.bits [decide (EC.Edwards25519.Listed (← vector? 32 y))]] | _ => none)]

end Run.Rfc9381Second
