import Run.Value
import Standards.Rfc9474Second

/-! A variant is given by its name in ASCII, and an error by its number, counted from 0 in the order of `Error`. An
argument `fail` is a failure of the generator. -/
namespace Run.Rfc9474Second
open Standards Standards.Rfc9474Second
open Rfc8017 (Positive PublicKey PrivateKey)

def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 8 c.toNat

def variant : Value → Option Variant
  | .bytes x => ([.PSS, .PSSZERO].flatMap fun s => [⟨s, .randomize⟩, ⟨s, .identity⟩]).find? fun v => ascii v.name = x
  | _ => none

def positive : Value → Option Positive
  | .int (.ofNat (x + 1)) => some ⟨x + 1, Nat.succ_pos x⟩
  | _ => none

def key (n e : Value) : Option PublicKey := do some ⟨← positive n, ← positive e⟩

def drawn (n : Nat) : Value → Option (RBG n)
  | .bytes x => some <$> vector? n x
  | .fail => some none
  | _ => none

def factor (n : Nat) : Value → Option (Option (Range 1 n))
  | .int (.ofNat r) => if h : _ then some (some ⟨r, h⟩) else none
  | .fail => some none
  | _ => none

def result {α : Type} (f : α → List Value) : Except Error α → List Value
  | .ok x => f x
  | .error e => [.fail, .int e.ctorIdx]

def ops : List Op := [
  ("size", fun | [.int (.ofNat n)] => some [.int (size 2 n), .int (size 256 n)] | _ => none),
  ("residue", fun
    | [n, .bytes x] => do let x := residue (← positive n) x; some [.int x.val, .bytes (octets x)]
    | _ => none),
  ("bezout", fun
    | [.int (.ofNat x), .int (.ofNat y)] => let (s, t) := bezout x y; some [.int (s * x + t * y)]
    | _ => none),
  ("inverse", fun
    | [.int (.ofNat x), n] => do some [(unit? (.ofNat (← positive n) x)).elim .fail (.int ·.inv.val)]
    | _ => none),
  ("slice", fun | [.bytes x, .int (.ofNat i), .int (.ofNat j)] => some [.bytes (slice x i j)] | _ => none),
  ("prepare", fun
    | [v, .bytes m, .bytes p] => do some [.bytes ((← variant v).preparation.prepare m (← vector? _ p))]
    | _ => none),
  ("message", fun | [v, .bytes m] => do some [((← variant v).preparation.message m).elim .fail .bytes] | _ => none),
  ("encode", fun
    | [v, .int (.ofNat b), .bytes m, s] => do
      some (result ([.bytes ·]) ((← variant v).options.encode b m (← drawn _ s)))
    | _ => none),
  ("blind", fun
    | [v, n, e, .bytes m, s, r] => do
      let (v, pk) := (← variant v, ← key n e)
      some (result (fun (b, i) => [.bytes b, .int i.val]) (v.options.blind pk m (← drawn _ s) (← factor _ r)))
    | _ => none),
  ("blindSign", fun
    | [n, e, n', d, .bytes b] => do
      some (result ([.bytes ·]) (Server.blindSign ⟨.first (← positive n') (← positive d), ← key n e⟩ b))
    | [n, e, p, q, dP, dQ, qInv, .bytes b] => do
      let sk := .second ⟨← positive p, ← positive q, ← positive dP, ← positive dQ, ← positive qInv, []⟩
      some (result ([.bytes ·]) (Server.blindSign ⟨sk, ← key n e⟩ b))
    | _ => none),
  ("finalize", fun
    | [v, n, e, .bytes m, .bytes b, .int i] => do
      let (v, pk) := (← variant v, ← key n e)
      some (result ([.bytes ·]) (v.options.finalize pk m b (i mod pk.n)))
    | _ => none),
  ("protocol", fun
    | [v, n, e, d, .bytes m, p, s, r] => do
      let (v, pk) := (← variant v, ← key n e)
      some (result (fun (m, s) => [.bytes m, .bytes s])
        (v.protocol ⟨.first pk.n (← positive d), pk⟩ m ⟨← drawn _ p, ← drawn _ s, ← factor _ r⟩))
    | _ => none),
  ("accept", fun
    | [v, n, e, .bytes m, .bytes s] => do some [((← variant v).accept (← key n e) m s).elim .fail .bytes]
    | _ => none),
  ("keyAlgorithm", fun | [] => some (keyAlgorithm.map fun n : Nat => .int n) | _ => none)]

end Run.Rfc9474Second
