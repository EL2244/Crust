import Run.Rfc7516Second
import Run.Rfc7518Second

namespace Run.Rfc8037Second
open Standards Standards.Rfc7515Second Standards.Rfc8037Second Run.Rfc7515Second

def key (k : Value) : Option (Result OKP) := do some (require .noKey (OKP.members.read (← mem.read k)))

def ops : List Op :=
  Rfc7515Second.ops ++ Rfc7516Second.ops ++
  refusing "okp" (fun
    | [k] => do some ((fun K => mem.write (Key.members.write (.inr K)) :: .bytes K.x :: K.d.toList.map fun d => .bytes d.toList) <$> (← key k))
    | _ => none) ++
  refusing "thumbprint" (fun
    | [k] => do
      let key ← key k
      some do
        let K ← key
        if h : _ then return [str.write K.canonical, asc.write (BASE64URL (K.thumbprint Fips180.SHA256.bytes h))] else throw Refusal.tooLong
    | _ => none) ++
  refusing "eddsa-sign" (fun
    | [k, .bytes input] => do some ((fun s => [.bytes s]) <$> ((← key k) >>= (·.sign input)))
    | _ => none) ++
  refusing "eddsa-validate" (fun
    | [e, k, .bytes input, .bytes signature] => do
      let e := if e == .int 1 then .plain else .multiplied
      some ((fun _ => [.int 1]) <$> ((← key k) >>= (·.validate e input signature)))
    | _ => none) ++
  refusing "xdh" (fun
    | [direction, checks, k, h, .bytes X] => do
      let (key, h) := (← key k, ← obj.read h)
      some do return [.bytes (← ECDH (checks == .int 1) (← key) h (Rfc7518Second.role direction X 1))]
    | _ => none)

end Run.Rfc8037Second
