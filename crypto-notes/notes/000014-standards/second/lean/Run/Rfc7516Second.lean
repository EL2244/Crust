import Run.Rfc7515Second

/-! DEFLATE is given by one plaintext and its compressed form. -/
namespace Run.Rfc7516Second
open Standards Standards.Rfc7515Second Standards.Rfc7516Second Standards.Rfc7518Second Run.Rfc7515Second

def deflate (plain compressed : Bytes) : Algorithms :=
  algorithms ⟨fun X => if X = plain then compressed else [], fun X => if X = compressed then plain else none⟩

def keying (role : Role) (keys acceptable : Value) : Option (Keying J) := do
  let acceptable ← (maybe names).read acceptable
  return Rfc8037Second.keying true role (← select keys) fun a => acceptable.all (Management.named.write a ∈ ·)

def recipients : Nat → List Value → Option (List (Object J × Keying J) × List Value)
  | 0, rest => some ([], rest)
  | n + 1, U :: keys :: .bytes X :: k :: rest => do
    let (others, rest) ← recipients n rest
    return ((← obj.read U, ← keying (.producer (coins X (← nat.read k))) keys (.int (-1))) :: others, rest)
  | _, _ => none

def kind (k : Option Kind) : List Value := [k.elim .fail fun k => .int (if k = .JWS then 3 else 5)]

def ops : List Op :=
  refusing "jwe-encrypt-compact" (fun
    | P :: .bytes plaintext :: .bytes compressed :: .bytes cek :: .bytes iv :: a => do
      let ([(_, keying)], t) ← recipients 1 a | none
      let _ := json (← table t)
      some ((fun s => [str.write s]) <$> encryptCompact (deflate plaintext compressed) (← str.read P) keying plaintext
        (vector? · cek) (vector? · iv))
    | _ => none) ++
  refusing "jwe-encrypt-json" (fun
    | P :: U :: .bytes aad :: .bytes plaintext :: .bytes compressed :: .bytes cek :: .bytes iv :: n :: a => do
      let (recipients, t) ← recipients (← nat.read n) a
      let _ := json (← table t)
      some ((fun j : JWE J => val.write (Rfc7516Second.general j) ::
          j.recipients.map fun r => val.write (Rfc7516Second.flattened j.toContent r)) <$>
        encrypt (deflate plaintext compressed) ⟨← (maybe str).read P, ← obj.read U⟩ recipients aad plaintext
          (vector? · cek) (vector? · iv))
    | _ => none) ++
  refusing "jwe-decrypt-compact" (fun
    | s :: keys :: acceptable :: strict :: extensions :: .bytes substitute :: .bytes plain :: .bytes compressed :: t => do
      let _ := json (← table t)
      some ((fun p => [.bytes p]) <$> decryptCompact (deflate plain compressed) (← support strict extensions)
        (← keying .recipient keys acceptable) (vector? · substitute) (← str.read s))
    | _ => none) ++
  refusing "jwe-decrypt-json" (fun
    | s :: keys :: acceptable :: strict :: extensions :: .bytes substitute :: .bytes plain :: .bytes compressed :: t => do
      let _ := json (← table t)
      some ((fun (p, o) => Value.bytes p :: o.map outcome) <$> decryptJSON (deflate plain compressed)
        (← support strict extensions) (← keying .recipient keys acceptable) (fun n i => vector? n ((substitute.drop (n * i)).take n)) (← str.read s))
    | _ => none) ++ [
  ("additional-data", fun
    | [P, .bytes aad] => do some [.bytes (additionalData (← (maybe str).read P) aad)]
    | _ => none),
  ("defined", fun _ => some [names.write Rfc7516Second.registered, names.write defined]),
  ("kind-by-periods", fun
    | [s] => do some (kind (Kind.byPeriods (← str.read s)))
    | _ => none),
  ("kind-by-members", fun
    | [m] => do some (kind (Kind.byMembers (← mem.read m)))
    | _ => none),
  ("kind-by-header", fun
    | [h] => do
      let h ← obj.read h
      some (kind (Kind.byAlg (supported Signature.named · |>.isOk) (supported Management.named · |>.isOk) h) ++
        kind (Kind.byEnc h))
    | _ => none)]

end Run.Rfc7516Second
