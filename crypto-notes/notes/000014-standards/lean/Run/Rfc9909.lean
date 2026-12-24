import Run.Pkix
import Standards.Rfc9909

/-! The forms are those of `Run.Pkix`. `addrnd = 0` asks for the deterministic variant, and `fail` is a failure of the
random bit generator. -/
namespace Run.Rfc9909
open Standards Standards.X690 Standards.Pkix Standards.Rfc9909 Run.Pkix Fips205

def ops : List Op := formatOps Algorithm ++ [
  ("algorithms", fun _ => some (SignatureAlgorithms.flatMap showSignature)),
  ("usage", fun
    | [.int cA] => some (table (keyUsage (cA = 1)))
    | [.int cA, .bytes x] => some (allowed (keyUsage (cA = 1)) x)
    | _ => none),
  -- The sizes in Table 1, the function F on zeros, and the identifier and value of the pre-hash function on no input.
  ("describe", fun
    | [.bytes id] => do
      let a ← identify Algorithm (← decode id)
      let _ := a.parameters
      let PH : List Value := match a with
        | .pure _ => []
        | .hash c => if h : _ then let (x, y) := c.preHash.switch [] h; [.bytes x, .bytes y] else []
      some <| [.int ((1 + k * (1 + Fips205.a) + h + d * len) * n), .int (2 * n), .int (4 * n),
        .bytes (F (toByte 0 _) (toByte 0 32) (toByte 0 _))] ++ PH
    | _ => none),
  ("elements", fun
    | [.bytes x] => do
      let K ← readPrivate Algorithm x
      let _ := K.algorithm.parameters
      let SK : PrivateKey := K.privateKey
      some <| [.bytes SK.seed, .bytes SK.prf, .bytes SK.PK.seed, .bytes SK.PK.root]
    | _ => none),
  ("consistent", fun | [.bytes x] => do some [truth (consistent (← readPrivate _ x))] | _ => none),
  ("signatures", fun | [.int (.ofNat total)] => some [truth (PermittedSignatures total)] | _ => none),
  ("validity", fun
    | [.int (.ofNat rate), .int (.ofNat period)] => some [truth (RecommendedValidity rate period)]
    | _ => none),
  -- The result is given by its hash under SHA-256.
  ("sign", fun
    | [.bytes x, .bytes M, addrnd] => do
      let K ← readPrivate Algorithm x
      let variant ← match addrnd with
        | .bytes r => (.hedged ∘ some) <$> vector? _ r
        | .fail => some (.hedged none)
        | _ => some .deterministic
      let some S := sign K (← decode M) variant >>= encode | some [.fail]
      if h : _ then some [.bytes (SHA_256 S h)] else none
    | _ => none),
  ("verify", fun
    | .bytes P :: .bytes S :: more => do some [truth (verify (← readPublic _ P) (← signed? S more))]
    | _ => none)]

end Run.Rfc9909
