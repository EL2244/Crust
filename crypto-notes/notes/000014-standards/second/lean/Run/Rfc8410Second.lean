import Run.X690Second
import Standards.Rfc8410Second

/-! A member of an enumeration is given by its place in the list, and so is a refusal. An absent component is `fail`,
and attributes are given as the encoding of a `SET OF`. -/
namespace Run.Rfc8410Second
open Standards Standards.X690Second Standards.Rfc8410Second Run.X690Second

def signer? (i : Value) : Option {a : Algorithm // a.Signs} := do
  let a ← nth Algorithm.all i
  if h : _ then some ⟨a, h⟩ else none
def text (s : String) : Value := .bytes (Rfc8032.ascii s)
def optional {α : Type} (f : Bytes → Option α) : Value → Option (Option α)
  | .bytes x => some <$> f x
  | _ => some none
def attributes? := optional (Ty.setOf Attribute).decode
def attributes (a : Option (Bag (Oid × Bag Encoding))) : Value := (a.bind (Ty.setOf Attribute).encode).elim .fail .bytes
def package (k : Package Algorithm Key Key) : List Value :=
  [.int k.algorithm.ctorIdx, .bytes k.privateKey, attributes k.attributes, k.publicKey.elim .fail (.bytes ·)]
def usages (p : Nat → Bool) : List Value := [.bits ((List.range 512).map p)]

def ops : List Op := List.flatten [[
  ("names", fun
    | [i] => do let a ← nth Algorithm.all i; some ([text a.name, text a.family, .int (certKeyUsage a)] ++ oid a.id)
    | _ => none),
  ("module", fun | [] => some (oid module) | _ => none),
  ("published", fun
    | [a, ca] => do let (a, ca) := (← nth Algorithm.all a, ← nth [false, true] ca); some (usages (Published a ca ·))
    | _ => none),
  ("permitted", fun
    | [a, ca, crl] => do
      let (a, s) := (← nth Algorithm.all a, Subject.mk (← nth [false, true] ca) (← nth [false, true] crl))
      some (usages (Permitted a s ·))
    | _ => none),
  ("issue", fun
    | [a, .bytes k, .bytes tbs] => do
      let a ← signer? a
      some [(issue a (← vector? _ k) (← Ty.any.decode tbs)).elim .fail .bytes]
    | _ => none),
  ("issuedBy", fun
    | [.bytes A, .bytes x] => do
      let A ← PublicKey.decode A
      some [bool (issuedBy .multiplied A x), bool (issuedBy .plain A x)]
    | _ => none),
  ("acceptPublic", fun
    | [.bytes x] => match acceptPublic x with
      | .error e => some [.fail, .int e.ctorIdx]
      | .ok A => some [.int A.1.ctorIdx, .bytes A.2]
    | _ => none),
  ("acceptPrivate", fun
    | [s, .bytes x] => do
      match acceptPrivate (← nth [false, true] s) x with
      | .error e => some [.fail, .int e.ctorIdx]
      | .ok k => some (package k)
    | _ => none),
  -- Diffie-Hellman on encoded keys.
  ("agree", fun
    | [.bytes k, .bytes A] => match acceptPrivate false k, acceptPublic A with
      | .ok ⟨.X25519, k, _, _⟩, .ok ⟨.X25519, A⟩ => some [.bytes (Rfc7748.X25519 k A)]
      | .ok ⟨.X448, k, _, _⟩, .ok ⟨.X448, A⟩ => some [.bytes (Rfc7748.X448 k A)]
      | _, _ => some [.fail]
    | _ => none)],
  codec "public" PublicKey (fun | [a, .bytes A] => do let a ← nth Algorithm.all a; some ⟨a, ← vector? _ A⟩ | _ => none)
    (fun A => [.int A.1.ctorIdx, .bytes A.2]),
  codec "private" PrivateKey
    (fun
      | [a, .bytes k, s, A] => do
        let a ← nth Algorithm.all a
        some ⟨a, ← vector? _ k, ← attributes? s, ← optional (vector? _) A⟩
      | _ => none) package,
  codec "anyPackage" anyPackage (fun _ => none)
    (fun k => [.bytes k.privateKey, attributes k.attributes, k.publicKey.elim .fail .bits] ++ oid k.algorithm.1)]

end Run.Rfc8410Second
