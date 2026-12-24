import Run.X690Second
import Standards.Rfc5480Second

/-! A member of an enumeration is given by its place in the list, and so is a refusal. An absent component is `fail`. -/
namespace Run.Rfc5480Second
open Standards Standards.X690Second Standards.Rfc5480Second Run.X690Second

def uses : List Use := [.unrestricted, .ecDH, .ecMQV]
def ints (v : List Value) : Option (List Int) := v.mapM (int? [·])

def ops : List Op := List.flatten [[
  ("use", fun | [i] => do some (oid (← nth uses i).id) | _ => none),
  ("curve", fun | [i] => do let c ← nth NamedCurve.all i; some (.int c.domain.2.n :: oid c.id) | _ => none),
  ("arc", fun
    | [i] => do some (oid (← nth [module, rsaEncryption, dsa, dhpublicnumber, keyExchangeAlgorithm] i))
    | _ => none),
  ("ofPoint", fun
    | [u, c, z, x, y] => do
      let c ← nth NamedCurve.all c
      let k := PublicKey.ofPoint (← nth uses u) c (← nth [false, true] z)
        (← Fq.ofNat? _ (← nat? x), ← Fq.ofNat? _ (← nat? y))
      some [(PublicKey.type.encode k).elim .fail .bytes]
    | _ => none),
  ("accept", fun
    | [v, .bytes x] => do
      match accept (← nth [.subgroup, .group] v) x with
      | .error e => some [.fail, .int e.ctorIdx]
      | .ok (u, ⟨c, x, y⟩) => some [.int u.ctorIdx, .int c.ctorIdx, .int (Fq.val x), .int (Fq.val y)]
    | _ => none),
  -- Whether the string is a valid key on the given curve.
  ("on", fun
    | [c, .bytes x] => do let c ← nth NamedCurve.all c; some [bool ((accept .subgroup x).toOption.any (·.2.1 = c))]
    | _ => none),
  -- The sets of the nine named bits that a rule allows, as a string of 512 bits.
  ("permitted", fun
    | [u, ca] => do
      let (u, ca) := (← nth uses u, ← nth [false, true] ca)
      some [.bits ((List.range 512).map (Permitted u ca ·))]
    | _ => none),
  ("general", fun
    | [ca] => do let ca ← nth [false, true] ca; some [.bits ((List.range 512).map (General ca ·))]
    | _ => none),
  ("recommendedUsage", fun | [] => some [.bits ((List.range 512).map (Recommended ·))] | _ => none),
  ("strength", fun | [n] => do some [(strength (← nat? n)).elim .fail (.int ·)] | _ => none),
  ("row", fun
    | [s] => do
      let s ← nat? s
      some ((digests s).map (.int ·.size) ++ (curves s).map (.int ·.ctorIdx) ++
        [(recommended s).1.elim .fail (.int ·.size), (recommended s).2.elim .fail (.int ·.ctorIdx)])
    | _ => none),
  ("algorithm?", fun
    | [.bytes x] => some [(Algorithm.type.decode x).elim .fail (.int <| Algorithm.all.idxOf ·.1)]
    | _ => none)],
  codec "key" PublicKey.type
    (fun | u :: .bytes p :: c => do if h : _ then some ⟨← nth uses u, ← oid? c, p, h⟩ else none | _ => none)
    (fun k => .int k.use.ctorIdx :: .bytes k.point :: oid k.curve),
  codec "anyKey" anyKey (fun _ => none)
    (fun k => .bits k.2 :: oid k.1.1 ++ k.1.2.elim [.fail] encoding),
  codec "keyUsage" KeyUsage (fun | [n] => nat? n | _ => none) ([.int ·]),
  codec "rsa" RSAPublicKey (fun | [.int n, .int e] => some (n, e) | _ => none) (fun v => [.int v.1, .int v.2]),
  codec "signature" SigValue (fun | [.int r, .int s] => some (r, s) | _ => none) (fun v => [.int v.1, .int v.2]),
  codec "dsaKey" DSAPublicKey int? ([.int ·]), codec "dhKey" DHPublicKey int? ([.int ·]),
  codec "kea" KEAParmsId bytes? ([.bytes ·]),
  codec "dss" DSSParms (fun | [.int p, .int q, .int g] => some ⟨p, q, g, ()⟩ | _ => none)
    (fun v => [.int v.1, .int v.2.1, .int v.2.2.1]),
  codec "dh" DomainParameters
    (fun
      | [.int p, .int g, .int q, j, .bits s, .int c] => some ⟨p, g, q, int? [j], some (s, c), ()⟩
      | [.int p, .int g, .int q, j] => some ⟨p, g, q, int? [j], none, ()⟩
      | _ => none)
    (fun ⟨p, g, q, j, v, _⟩ => [.int p, .int g, .int q, j.elim .fail .int] ++ v.elim [] fun v => [.bits v.1, .int v.2])]

end Run.Rfc5480Second
