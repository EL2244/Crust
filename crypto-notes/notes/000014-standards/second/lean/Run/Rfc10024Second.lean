import Run.Fips203
import Run.Rfc9846Second
import Standards.Rfc10024Second

namespace Run.Rfc10024Second
open Standards Standards.Rfc9846Second Standards.Rfc10024Second Rfc9846Second Fips203

def hybrid (G : Hybrid) (secret : Bytes → Option G.ecdhe.Secret) : List Op := [
  ("offer", fun
    | [d, z, .bytes x] => do orFail pair (← G.offer (← random? d) (← random? z) (← secret x))
    | _ => none),
  ("answer", fun
    | [.bytes share, m, .bytes y] => do
      received (fun r => [.bytes r.1, .bytes r.2]) (← G.answer share (← random? m) (← secret y))
    | _ => none),
  ("finish", fun
    | [.bytes dk, .bytes x, .bytes share] => do received (vec <| some ·) (← G.finish (← vector? _ dk) (← secret x) share)
    | _ => none),
  -- The client's two steps, from the seed d ‖ z.
  ("client", fun
    | [.bytes seed, .bytes x, .bytes share] => do
      let (offer, dk) ← ← G.offer (vector? _ (seed.take 32)) (vector? _ (seed.drop 32)) (← secret x)
      some (.bytes offer :: received (vec <| some ·) (← G.finish dk (← secret x) share))
    | _ => none)]

def ops : List Op :=
  ([("X25519MLKEM768", hybrid X25519MLKEM768 (vector? 32)),
    ("SecP256r1MLKEM768", hybrid SecP256r1MLKEM768 fun x => interval _ (value x)),
    ("SecP384r1MLKEM1024", hybrid SecP384r1MLKEM1024 fun x => interval _ (value x))].flatMap fun (name, ops) =>
      ops.map fun (op, f) => (s!"{name}.{op}", f)) ++ ([
  ("named", fun
    | [.int (.ofNat c)] => some ((named c).elim [.fail] fun G => bit G.kemFirst ::
      [G.keyLength, G.ciphertextLength, G.ecdhe.shareLength, G.ecdhe.secretLength].map fun x : Nat => .int x)
    | _ => none),
  ("obsoleted", fun | [] => bytes (NamedGroupList.write obsoleted) | _ => none)] : List Op)

end Run.Rfc10024Second
