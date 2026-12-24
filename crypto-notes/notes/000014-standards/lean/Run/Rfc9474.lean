import Run.Rfc8017
import Standards.Rfc9474

/-! A public key is `n e`, and a private key comes last, as in `Run.Rfc8017`. The name of an operation ends in the variant. -/
namespace Run.Rfc9474
open Standards Standards.Rfc8017 Standards.Rfc9474 Run.Rfc8017

def blind (n : Nat) : Value → Option (random_integer_uniform 1 n)
  | .int (.ofNat r) => if h : _ then some ⟨r, h⟩ else none
  | _ => none

def variant (name : String) (V : Variant) : List Op :=
  let P := V.toParameters
  List.map (fun ((s, f) : Op) => (s ++ "-" ++ name, f)) [
  ("Prepare", fun | [.bytes msg, random] => do some [(V.preparation.Prepare msg (← rbg 32 random)).elim .fail .bytes] | _ => none),
  ("message", fun | [.bytes msg] => some [if h : _ then .bytes (V.preparation.applicationMessage msg h) else .fail] | _ => none),
  ("Blind", fun
    | [n, e, .bytes msg, salt, r] => do
      let pk ← publicKey [n, e]
      some ((Blind P pk msg (← rbg _ salt) (← blind _ r)).elim [.fail] fun (b, inv) => [.bytes b, .int inv])
    | _ => none),
  -- Pairs of a salt and a blind, after which the generator fails.
  ("Blind-retried", fun
    | n :: e :: .bytes msg :: draws => do
      let pk ← publicKey [n, e]
      let draws ← (List.range (draws.length / 2)).mapM fun i => do
        some (← rbg P.salt_len (← draws[2 * i]?), ← blind pk.n (← draws[2 * i + 1]?))
      let last ← draws.getLast?
      let draw i := draws.getD i (none, last.2)
      let result ← Blind.retried P pk msg (draw · |>.1) (draw · |>.2)
      some (bool (blindingError P pk msg (draw 0).1 (draw 0).2) :: result.elim [.fail] fun (b, inv) => [.bytes b, .int inv])
    | _ => none),
  ("Finalize", fun
    | [n, e, .bytes msg, .bytes blind_sig, .int (.ofNat inv)] => do
      some [octets (Finalize P (← publicKey [n, e]) msg blind_sig inv)]
    | _ => none),
  ("Verify", fun | [n, e, .bytes msg, .bytes sig] => do some [bool (Verify P (← publicKey [n, e]) msg sig)] | _ => none),
  ("protocol", fun
    | n :: e :: .bytes msg :: random :: salt :: r :: sk => do
      let pk ← publicKey [n, e]
      some ((protocol V pk (← privateKey sk) msg (← rbg 32 random) (← rbg _ salt) (← blind _ r)).elim [.fail]
        fun (m, sig) => [.bytes m, .bytes sig])
    | _ => none),
  ("recommended", fun
    | [] => some [@bool (RecommendedVariant V) (by unfold RecommendedVariant; infer_instance)]
    | _ => none),
  ("PermittedVariant", fun
    | [.bits [x]] => some [@bool (PermittedVariant V x) (by unfold PermittedVariant; infer_instance)]
    | _ => none),
  -- The required form is a given first byte.
  ("RecommendedMessage", fun
    | [.bytes [b], .bytes msg] =>
      some [@bool (RecommendedMessage (·.head? = some b) V.preparation msg) (by unfold RecommendedMessage; infer_instance)]
    | _ => none),
  ("RecommendedUse", fun
    | [.bits [x, y]] => some [@bool (RecommendedUse V x y) (by unfold RecommendedUse; infer_instance)]
    | _ => none),
  ("encode", fun
    | [.bytes msg, .int (.ofNat emBits), salt] => do
      some [octets (EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg emBits (← rbg _ salt) P.takes)]
    | _ => none)]

def ops : List Op :=
  variant "PSS-Randomized" RSABSSA_SHA384_PSS_Randomized ++
  variant "PSSZERO-Randomized" RSABSSA_SHA384_PSSZERO_Randomized ++
  variant "PSS-Deterministic" RSABSSA_SHA384_PSS_Deterministic ++
  variant "PSSZERO-Deterministic" RSABSSA_SHA384_PSSZERO_Deterministic ++ [
  ("BlindSign", fun
    | n :: e :: .bytes blinded_msg :: sk => do
      some [octets (BlindSign (← publicKey [n, e]) (← privateKey sk) blinded_msg)]
    | _ => none),
  ("PermittedKeys", fun x => do
    let keys ← (List.range (x.length / 2)).mapM fun i => publicKey ((x.drop (2 * i)).take 2)
    some [@bool (PermittedKeys keys) (by unfold PermittedKeys; infer_instance)]),
  ("PermittedUses", fun x => do
    let uses ← (List.range (x.length / 3)).mapM fun i => do
      let .int name ← x[3 * i + 2]? | none
      some (← publicKey ((x.drop (3 * i)).take 2), name)
    some [@bool (PermittedUses uses) (by unfold PermittedUses; infer_instance)]),
  ("PermittedIssuerKey", fun
    | n :: e :: .int (.ofNat u) :: x => do
      let keys ← (List.range ((x.length - u) / 2)).mapM fun i => publicKey ((x.drop (u + 2 * i)).take 2)
      some [@bool (PermittedIssuerKey keys (← publicKey [n, e]) (← nats (x.take u)))
        (by unfold PermittedIssuerKey; infer_instance)]
    | _ => none),
  ("variants", fun
    | [] => some (variants.flatMap fun V => [.int V.salt_len, bool (V.preparation = .randomized)])
    | _ => none),
  ("PermittedAlgorithm", fun
    | [.bytes x] => do
      let a ← X690.decode x
      some [@bool (PermittedAlgorithm a) (by unfold PermittedAlgorithm; infer_instance)]
    | _ => none),
  ("uniform", fun
    | [.int (.ofNat M), .int (.ofNat N), .int (.ofNat R)] =>
      let value : Option (random_integer_uniform M N) := if h : _ then some ⟨R, h⟩ else none
      some [bool value.isSome]
    | _ => none),
  ("numbers", fun
    | [.int (.ofNat x), n] => do
      let [n] ← positive [n] | none
      some [.int (bit_len n), int (inverse_mod x n), bool (is_coprime x n)]
    | _ => none),
  ("slice", fun
    | [.bytes x, .int (.ofNat i), .int (.ofNat j)] => some [if h : _ then .bytes (slice x i j h) else .fail]
    | _ => none)]

end Run.Rfc9474
