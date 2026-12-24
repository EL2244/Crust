import Run.Value
import Standards.Rfc9382Second

/-! A role is `0` for A and `1` for B. `M` and `N` are given by their encodings, or as `-1` for those of section 6. A
run shows the messages sent, and then the result, `fail` with a number for the reason, or `0` if the party waits. -/
namespace Run.Rfc9382Second
open Standards Standards.Rfc9382Second

def groups : List (String × Group) := [("P256", .P256), ("P384", .P384), ("P521", .P521),
  ("edwards25519", .edwards25519), ("edwards448", .edwards448)]
def hashes : List (String × SHA) := [("SHA256", .SHA256), ("SHA512", .SHA512)]
def macs : List (String × MAC) := [("HMAC", .HMAC), ("CMAC", .CMAC)]

def role : Int → Option Role
  | 0 => some .A
  | 1 => some .B
  | _ => none

def pair {α : Type} (a b : α) : Role → α
  | .A => a
  | .B => b

def fin (p : Nat) : Value → Option (Fin p)
  | .int (.ofNat x) => if h : x < p then some ⟨x, h⟩ else none
  | _ => none

def element (g : Group) (r : Role) : Value → Option g.Element
  | .int (-1) => some (g.element r)
  | .bytes X => g.setting.decode X
  | _ => none

def strings (x : List Value) : Option (List Bytes) := x.mapM fun | .bytes X => some X | _ => none

def shown {n : Nat} : List Bytes × Option (Except Abort (Vector Byte n)) → List Value
  | (sent, result) => sent.map .bytes ++ match result with
    | none => [.int 0]
    | some (.ok K) => [.bytes K]
    | some (.error e) => [.fail, .int (match e with | .element => 1 | .confirmation => 2 | .domain => 3)]

def shared (g : Group) : List Value → Option (Shared g.setting × List Value)
  | M :: N :: .bytes A :: .bytes B :: .bytes aad :: w :: rest => do
    if h : _ then some (⟨pair (← element g .A M) (← element g .B N), pair A B, ⟨aad, h⟩, ← fin _ w⟩, rest) else none
  | _ => none

def result (x : Option Bytes) : List Value := [x.elim .fail .bytes]

/-- Every combination of the columns of Table 1, with its name. -/
def suites : List (String × Group × SHA × MAC) :=
  groups.flatMap fun (a, g) => hashes.flatMap fun (b, f) => macs.map fun (c, m) => (s!"{a}-{b}-{c}", g, f, m)

def protocol (name : String) : Group × SHA × MAC → List Op
  | (g, f, m) => [
    ("values-" ++ name, fun args => do
      let (s, [x, y]) ← shared g args | none
      let (x, y) := (← fin _ x, ← fin _ y)
      let share := pair (s.share .A x) (s.share .B y)
      let K := s.K .A x (share .B)
      let TT ← s.TT share K
      let digest := halves (← (suite f m).Hash TT)
      let (Ke, Kc) ← s.keys (suite f m) TT
      let (_, cA, cB) ← s.secrets (suite f m) .A x (share .B)
      some (([share .A, share .B, K, s.K .B y (share .A)].map g.setting.encode ++
        [TT, digest .A, digest .B, Ke, Kc .A, Kc .B, cA, cB]).map .bytes)),
    ("party-" ++ name, fun args => do
      let (s, .int r :: x :: arriving) ← shared g args | none
      some (shown ((s.party (suite f m) (← role r) (← fin _ x)).run (← strings arriving))))]

def group (name : String) (g : Group) : List Op := [
  ("printed-" ++ name, fun
    | [.int r] => do let r ← role r; some [.bytes (bytesBE (g.printed r)), .bytes (g.seed r)]
    | _ => none),
  ("element-" ++ name, fun | [.int r] => do some [.bytes (g.setting.encode (g.element (← role r)))] | _ => none),
  ("generate-" ++ name, fun
    | [.bytes seed] => if h : _ then (g.generate seed h).map fun X => [.bytes X] else none
    | _ => none),
  ("candidate-" ++ name, fun
    | [.bytes seed, .int (.ofNat i)] => if h : _ then some [.bytes (g.candidate seed h i)] else none
    | _ => none),
  ("suitable-" ++ name, fun | [.bytes X] => do some [.bits [g.suitable (← vector? _ X)]] | _ => none),
  ("recode-" ++ name, fun | [.bytes X] => some (result ((g.setting.decode X).map g.setting.encode)) | _ => none),
  ("w-" ++ name, fun
    | [.bytes X] => let w := g.setting.w X; some [.int w.val, .bytes (g.setting.scalar w)]
    | _ => none)]

/-- The inputs of `hash_to_curve`. -/
def variants (name : String) (f : SHA) : List Op := [
  ("per-user-" ++ name, fun
    | [.int r, .bytes A, .bytes B] => do some (result (perUser some (suite f .HMAC) (pair A B) (← role r)))
    | _ => none),
  ("symmetric-" ++ name, fun | [.int r] => do some (result (symmetric some (suite f .HMAC) (← role r))) | _ => none),
  ("HKDF-" ++ name, fun
    | [.bytes ikm, .bytes salt, .bytes info, .int (.ofNat L)] => some (result ((HKDF f.H ikm salt info L).map (·.toList)))
    | _ => none)]

def row : Group × SHA × MAC → Value
  | (g, f, m) => .int (100 * g.ctorIdx + 10 * f.ctorIdx + m.ctorIdx)

def ops : List Op :=
  suites.flatMap protocol.uncurry ++ groups.flatMap group.uncurry ++ hashes.flatMap variants.uncurry ++ [
  ("framed", fun args => do some (result (framed (← strings args)))),
  ("other-curve", fun | [.int r, .bytes x] => do some (result (otherCurve some x (← role r))) | _ => none),
  ("table", fun | [] => some (table1.map row) | _ => none)]

end Run.Rfc9382Second
