import Run.Rfc7515Second

namespace Run.Rfc7518Second
open Standards Standards.Rfc7515Second Standards.Rfc7516Second Standards.Rfc7518Second Run.Rfc7515Second

def key (k : Value) : Option (Result Key) := do some (require .noKey (Key.members.read (← mem.read k)))

def role (direction : Value) (X : Bytes) (k : Nat) : Role := if direction == .int 0 then .producer (coins X k) else .recipient

def level : Requirement → String
  | .Required => "Required" | .«Recommended+» => "Recommended+" | .Recommended => "Recommended"
  | .«Recommended-» => "Recommended-" | .Optional => "Optional"

def oid (id : Option X690.OID) : Value := (id.map fun id => ".".intercalate (id.map toString)).elim .fail str.write

def numbers (f : List Nat) : List Value := f.map nat.write

def parts : Key → List Value
  | .EC K => numbers ([K.crv.bits, Fq.val K.Q.val.1, Fq.val K.Q.val.2] ++ K.d.toList.map (·.val))
  | .RSA K => numbers <| List.map (·.val) ([K.P.val.n, K.P.val.e] ++ K.private.toList.flatMap fun (d, other) => d :: other.toList.flatMap
      fun S => [S.p, S.q, S.dP, S.dQ, S.qInv] ++ S.triplets.flatMap fun T => [T.r, T.d, T.t])
  | .oct k => [.bytes k]

def ops : List Op :=
  format "uint" Base64urlUInt val (one nat) ++ format "pkcs7" pkcs7 bytes (one bytes) ++
  ([32, 48, 66].flatMap fun n => format s!"pair{n}" (pair n) bytes
    ⟨fun (R, S) => numbers [R, S], fun | [R, S] => do some (← nat.read R, ← nat.read S) | _ => none⟩) ++
  refusing "jwk" (fun
    | [k] => do some ((fun K => mem.write (Key.members.write K) :: str.write (level K.requirement) :: parts K) <$> (← key k))
    | _ => none) ++
  refusing "sign" (fun
    | [alg, k, .bytes X, n, .bytes input] => do
      ExceptT.run ((fun s => [.bytes s]) <$> signer (V := J) (coins X (← nat.read n)) (← key k) (← asc.read alg) .empty input)
    | _ => none) ++
  refusing "validate" (fun
    | [alg, k, .bytes input, .bytes signature] => do
      let key ← key k
      some ((fun _ => [.int 1]) <$> validator (V := J) (fun _ => key) (fun _ => true) (← asc.read alg) .empty input signature)
    | _ => none) ++
  refusing "content" (fun
    | enc :: .bytes K :: .bytes IV :: .bytes A :: a => do
      let E := (← Encryption.named.read (← str.read enc)).content
      let (some K, some IV) := (vector? _ K, vector? _ IV) | some (throw .invalid)
      match a with
      | [.bytes P] => some ((fun (C, T) => [.bytes C, .bytes T]) <$> E.encrypt K IV A P)
      | [.bytes C, .bytes T] => some ((fun P => [.bytes P]) <$> E.decrypt K IV A C T)
      | _ => none
    | _ => none) ++
  refusing "cbc-steps" (fun
    | [enc, .bytes K, .bytes IV, .bytes A, .bytes E] => do
      let .CBC s ← Encryption.named.read (← str.read enc) | none
      let (K, IV) := (← vector? _ K, ← vector? _ IV)
      some do return [.bytes (s.cbc.MAC_KEY K), .bytes (s.cbc.ENC_KEY K), .bytes (← AES_CBC_HMAC_SHA2.AL A),
        .bytes (← s.cbc.M K IV A E), .bytes (← s.cbc.T K IV A E)]
    | _ => none) ++
  refusing "ecdh" (fun
    | [direction, k, h, n] => do
      let (key, h, n) := (← key k, ← obj.read h, ← nat.read n)
      some do return [.bytes (← ECDH (← key) h (role direction [] n))]
    | _ => none) ++
  refusing "other-info" (fun
    | [id, apu, apv, n] => do
      some ((fun x => [.bytes x]) <$>
        OtherInfo (← asc.read id) (← (maybe bytes).read apu) (← (maybe bytes).read apv) (← nat.read n))
    | _ => none) ++
  refusing "concat-kdf" (fun
    | [.bytes Z, .bytes info, n] => do some ((fun x => [.bytes x]) <$> concatKDF Z info (← nat.read n))
    | _ => none) ++
  refusing "manage" (fun
    | [direction, k, h, .bytes X, n, length, .bytes Y] => do
      let (key, h, n, length) := (← key k, ← obj.read h, ← nat.read n, ← nat.read length)
      some do
        let mode ← keying (role direction X n) (fun _ => key) (fun _ => true) (← algorithm h) h length
        if direction == .int 0 then
          let (CEK, EK) ← mode.send (vector? length Y)
          return [.bytes CEK, .bytes EK]
        else return [.bytes (← mode.receive (n := length) none Y)]
    | _ => none) ++ [
  ("salt", fun
    | [alg, .bytes X] => do some [.bytes (salt (← str.read alg) X)]
    | _ => none),
  ("registered", fun
    | [name] => do
      let name ← str.read name
      some (((fun a => [str.write "alg", str.write (level a.requirement), oid a.oid]) <$> Signature.named.read name <|>
        (fun a => [str.write "alg", str.write (level a.requirement), oid a.oid, names.write a.parameters]) <$>
          Management.named.read name <|>
        (fun a => [str.write "enc", str.write (level a.requirement), oid a.oid, nat.write a.content.keyLength,
          nat.write a.content.ivLength]) <$> Encryption.named.read name <|>
        (fun c => [str.write "crv", str.write (level c.requirement), nat.write c.octets]) <$> Crv.named.read name).getD [.fail])
    | _ => none)]

end Run.Rfc7518Second
