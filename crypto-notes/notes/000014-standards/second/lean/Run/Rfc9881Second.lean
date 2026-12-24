import Run.Rfc8410Second
import Standards.Rfc9881Second

/-! A long result is given by its digest, the first 32 octets of SHAKE256. A stored key is given as a seed and an
expanded key, either of which may be `fail`, and so may the output of the random bit generator. -/
namespace Run.Rfc9881Second
open Standards Standards.X690Second Standards.Rfc9881Second Run.X690Second Run.Rfc8410Second

def digest (x : Bytes) : Value := .bytes (Fips204.H x 32)
def stored? (s n : Nat) (ξ sk : Value) : Option (Stored s n) := do
  match ← optional (vector? s) ξ, ← optional (vector? n) sk with
  | some ξ, none => some (.seed ξ)
  | none, some sk => some (.expandedKey sk)
  | some ξ, some sk => some (.both ξ sk)
  | none, none => none
def stored {s n : Nat} : Stored s n → List Value
  | .seed ξ => [.bytes ξ, .fail]
  | .expandedKey sk => [.fail, digest sk]
  | .both ξ sk => [.bytes ξ, digest sk]
def outcome {α : Type} (f : α → Value) : Except Failure α → List Value
  | .error e => [.fail, .int e.ctorIdx]
  | .ok a => [f a]

def ops : List Op := List.flatten [[
  ("level", fun
    | [i] => do
      let l ← nth Level.all i
      let P := l.parameters
      let size {n : Nat} (_ : Option (Vector Byte n)) : Value := .int n
      some ([.int l.category, .int P.k, .int P.ℓ, .int P.η, size (none : Option l.Signature),
        size (none : Option l.Public), .int l.expandedSize] ++ oid l.id)
    | _ => none),
  ("module", fun | [] => some (oid module) | _ => none),
  ("permitted", fun | [ca] => do let ca ← nth [false, true] ca; some (usages (Permitted ca ·)) | _ => none),
  ("issue", fun
    | [i, .bytes ξ, .bytes tbs, rnd] => do
      let l ← nth Level.all i
      let some (_, _, sk) ← generate l (vector? _ ξ) | none
      some (outcome digest (← issue l sk (← Ty.any.decode tbs) (← optional (vector? _) rnd)))
    | _ => none),
  ("generate", fun
    | [i, ξ] => do
      let keys ← generate (← nth Level.all i) (← optional (vector? _) ξ)
      some (keys.elim [.fail] fun (ξ, pk, sk) => [.bytes ξ, digest pk, digest sk])
    | _ => none),
  ("issuedBy", fun | [.bytes pk, .bytes x] => do some [bool (← issuedBy (← PublicKeyInfo.decode pk) x)] | _ => none),
  ("accept", fun
    | [check, .bytes x] => do
      match ← accept (← nth [false, true] check) x with
      | .error e => some [.fail, .int e.ctorIdx]
      | .ok ⟨l, pk, _⟩ => some [.int l.ctorIdx, digest pk]
    | _ => none),
  ("raw", fun
    | [i, .bytes x] => do let l ← nth Level.all i; some [(l.publicKey.decode x).elim .fail (digest ·)]
    | _ => none),
  ("computeMu", fun
    | [i, .bytes pk, .bytes M, .bytes ctx] => do
      let l ← nth Level.all i
      if h : _ then some [.bytes (@Computeμ l.parameters (← vector? _ pk) (bitsOfBytesLsb M) ⟨ctx, h⟩)]
      else some [.fail]
    | _ => none),
  ("signMu", fun
    | [i, .bytes ξ, .bytes μ, rnd] => do
      let l ← nth Level.all i
      some (outcome (digest ·) (← @Signμ l.parameters (← expand l (← vector? _ ξ)).2 μ (← optional (vector? _) rnd)))
    | _ => none),
  ("signInternal", fun
    | [i, .bytes ξ, .bytes M, .bytes rnd] => do
      let l ← nth Level.all i
      let σ ← @Signμ_internal l.parameters (← expand l (← vector? _ ξ)).2 (.message (bitsOfBytesLsb M))
        (← vector? _ rnd)
      some [digest σ]
    | _ => none)],
  codec "public" PublicKeyInfo
    (fun | [i, .bytes pk] => do let l ← nth Level.all i; some ⟨l, ← vector? _ pk⟩ | _ => none)
    (fun pk => [.int pk.1.ctorIdx, digest pk.2]),
  codec "private" PrivateKeyInfo
    (fun
      | [i, ξ, sk, pk] => do let l ← nth Level.all i; some ⟨l, ← stored? _ _ ξ sk, none, ← optional (vector? _) pk⟩
      | _ => none)
    (fun k => .int k.algorithm.ctorIdx :: stored k.privateKey ++ [k.publicKey.elim .fail (digest ·)])]

end Run.Rfc9881Second
