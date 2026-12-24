import Run.Pkix
import Standards.Rfc8410

/-! The forms are those of `Run.Pkix`. An algorithm is given by its place in section 3. -/
namespace Run.Rfc8410
open Standards Standards.X690 Standards.Pkix Standards.Rfc8410 Run.Pkix

def algorithm? (n : Nat) : Option Algorithm := KeyFormat.set[n]?

def ops : List Op := formatOps Algorithm ++ [
  ("algorithms", fun _ => some ([sa_Ed25519, sa_Ed448].flatMap showSignature ++
    [kaa_X25519, kaa_X448].flatMap showAgreement)),
  ("key-pair", fun
    | [.bytes x] => some (orFail do
      let K ← readPrivate Algorithm x
      some <| [der (PublicKey.mk K.algorithm (publicKey _ K.privateKey)).subjectPublicKeyInfo, truth (consistent K)])
    | _ => none),
  ("masked", fun
    | [.bytes x] => do let K ← readPrivate Algorithm x; some [truth (masked K.algorithm K.privateKey)]
    | _ => none),
  ("well-formed", fun | [.bytes x] => do some [truth (wellFormed (← readPublic _ x))] | _ => none),
  ("reduced", fun | [.bytes x] => do some [truth (reduced (← readPublic _ x))] | _ => none),
  ("names", fun
    | [.int (.ofNat a)] => do let a ← algorithm? a; some ([a.name, a.genericName].map (.bytes <| Rfc8032.ascii ·))
    | _ => none),
  ("uses", fun l => do some [truth (PermittedUses (← l.mapM fun | .int (.ofNat a) => algorithm? a | _ => none))]),
  ("shared", fun
    | [.bytes x, .bytes y] => some (orFail do
      match ← readPrivate Algorithm x, ← readPublic Algorithm y with
      | ⟨.X25519, k, _, _⟩, ⟨.X25519, u⟩ => some [.bytes (Rfc7748.X25519 k u)]
      | ⟨.X448, k, _, _⟩, ⟨.X448, u⟩ => some [.bytes (Rfc7748.X448 k u)]
      | _, _ => none)
    | _ => none),
  ("usage", fun | [.int (.ofNat a), .int cA] => do some (table (keyUsage (← algorithm? a) (cA = 1))) | _ => none),
  ("usage-9295", fun
    | [.int (.ofNat a), .int cA, .int crl] => do some (table (Rfc9295.keyUsage (← algorithm? a) (cA = 1) (crl = 1)))
    | [.int (.ofNat a), .int cA, .int crl, .bytes x] => do
      some (allowed (Rfc9295.keyUsage (← algorithm? a) (cA = 1) (crl = 1)) x)
    | _ => none),
  ("sign", fun
    | [.bytes k, .bytes M] => do some [(sign (← readPrivate _ k) (← decode M)).elim .fail der]
    | _ => none),
  -- With the equation multiplied by the cofactor, and without.
  ("verify", fun
    | .bytes P :: .bytes S :: more => do
      let (P, S) := (← readPublic _ P, ← signed? S more)
      some <| [truth (verify .multiplied P S), truth (verify .plain P S)]
    | _ => none)]

end Run.Rfc8410
