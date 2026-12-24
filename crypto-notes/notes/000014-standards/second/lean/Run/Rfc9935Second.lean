import Run.Rfc9881Second
import Standards.Rfc9935Second

/-! The forms are those of the second text of RFC 9881. -/
namespace Run.Rfc9935Second
open Standards Standards.X690Second Standards.Rfc9935Second Run.X690Second Run.Rfc8410Second
open Run.Rfc9881Second (digest stored? stored)

def ops : List Op := List.flatten [[
  ("level", fun
    | [i] => do
      let l ← nth Level.all i
      some ([.int l.category, .int (384 * l.parameters.k + 32), .int (768 * l.parameters.k + 96)] ++ oid l.id)
    | _ => none),
  ("permitted", fun | [] => some (usages (Permitted ·)) | _ => none),
  ("generate", fun
    | [i, d, z] => do
      let keys ← generate (← nth Level.all i) (← optional (vector? _) d) (← optional (vector? _) z)
      some (keys.elim [.fail] fun (ek, dk, d, z) => [digest ek, digest dk, .bytes d, .bytes z])
    | _ => none),
  ("accept", fun
    | [check, .bytes x, m] => do
      match ← accept (← nth [false, true] check) x (← optional (vector? _) m) with
      | .error e => some [.fail, .int e.ctorIdx]
      | .ok ⟨l, ek, _⟩ => some [.int l.ctorIdx, digest ek]
    | _ => none),
  ("raw", fun
    | [i, .bytes x] => do let l ← nth Level.all i; some [(l.publicKey.decode x).elim .fail (digest ·)]
    | _ => none)],
  codec "public" PublicKeyInfo
    (fun | [i, .bytes ek] => do let l ← nth Level.all i; some ⟨l, ← vector? _ ek⟩ | _ => none)
    (fun ek => [.int ek.1.ctorIdx, digest ek.2]),
  codec "private" PrivateKeyInfo
    (fun
      | [i, ξ, dk, ek] => do let l ← nth Level.all i; some ⟨l, ← stored? _ _ ξ dk, none, ← optional (vector? _) ek⟩
      | _ => none)
    (fun k => .int k.algorithm.ctorIdx :: stored k.privateKey ++ [k.publicKey.elim .fail (digest ·)]),
  Rfc9881Second.ops.filter (·.1 = "issuedBy")]

end Run.Rfc9935Second
