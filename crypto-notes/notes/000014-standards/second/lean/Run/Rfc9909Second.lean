import Run.Rfc9881Second
import Standards.Rfc9909Second

/-! An algorithm is given by the last component of its identifier. A signature that is computed is given by its
digest, and `addrnd = 0` asks for the deterministic variant. -/
namespace Run.Rfc9909Second
open Standards Standards.X690Second Standards.Rfc9909Second Run.X690Second Run.Rfc8410Second
open Run.Rfc9881Second (digest)

def algorithm? (i : Value) : Option Algorithm := do
  let i ← nat? i
  Algorithm.all.find? (·.id.rest.getLast? = some i)
def number (a : Algorithm) : Value := a.id.rest.getLast?.elim .fail (.int ·)
def variant? (n : Nat) : Value → Option (Fips205.Variant n)
  | .int 0 => some .deterministic
  | v => .hedged <$> optional (vector? n) v
def public? (a : Algorithm) (x : Bytes) : Option a.Public := do
  (rawPublic .octetString a).decode (← Ty.octetString.encode x)
def private? (a : Algorithm) (x : Bytes) : Option a.Private := do (rawPrivate a).decode (← Ty.octetString.encode x)
def parts (a : Algorithm) (PK : a.Public) : List Value := letI := a.parameters; [.bytes PK.seed, .bytes PK.root]

def ops : List Op := List.flatten [[
  -- The four choices, the category, the three sizes and the pre-hash function.
  ("algorithm", fun
    | [i] => do
      let some a := algorithm? i | some [.fail]
      let size {n : Nat} (_ : Option (Vector Byte n)) : Value := .int n
      some ([bool a.prehash, bool a.shake, .int a.level, bool a.fast, .int a.category, size (none : Option a.Signature),
        .int (2 * a.n), .int (4 * a.n), .int a.hash.ctorIdx] ++ oid a.id)
    | _ => none),
  ("module", fun | [] => some (oid module) | _ => none),
  ("permitted", fun | [ca] => do let ca ← nth [false, true] ca; some (usages (Permitted ca ·)) | _ => none),
  ("sign", fun
    | [i, .bytes SK, .bytes M, v] => do
      let a ← algorithm? i
      some [(sign a (← private? a SK) M (← variant? _ v)).elim .fail (digest ·)]
    | _ => none),
  ("verify", fun
    | [i, .bytes PK, .bytes M, .bytes σ] => do
      let a ← algorithm? i
      some [bool (verify a (← public? a PK) M (← vector? _ σ))]
    | _ => none),
  -- Whether the certificate that is issued is accepted under the public part of the key.
  ("issue", fun
    | [i, .bytes SK, .bytes tbs, v] => do
      let a ← algorithm? i
      let SK ← private? a SK
      some [(issue a SK (← Ty.any.decode tbs) (← variant? _ v)).elim .fail fun x =>
        bool (issuedBy ⟨a, letI := a.parameters; SK.PK⟩ x)]
    | _ => none),
  ("issuedBy", fun | [.bytes PK, .bytes x] => do some [bool (issuedBy (← PublicKeyInfo.decode PK) x)] | _ => none)],
  codec "public" PublicKeyInfo (fun | [i, .bytes x] => do let a ← algorithm? i; some ⟨a, ← public? a x⟩ | _ => none)
    (fun PK => number PK.1 :: parts _ PK.2),
  codec "private" PrivateKeyInfo
    (fun
      | [i, .bytes SK, PK] => do let a ← algorithm? i; some ⟨a, ← private? a SK, none, ← optional (public? a) PK⟩
      | _ => none)
    (fun k => letI := k.algorithm.parameters
      [number k.algorithm, .bytes k.privateKey.seed, .bytes k.privateKey.prf] ++ parts _ k.privateKey.PK ++
        k.publicKey.elim [.fail] (parts _))]

end Run.Rfc9909Second
