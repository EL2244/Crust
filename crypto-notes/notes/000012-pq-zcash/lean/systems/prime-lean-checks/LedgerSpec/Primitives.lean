/-! Words, calls, programs. -/
namespace PrimeDesign
abbrev W := BitVec 256
abbrev Str := List UInt8
/-- Tests over a list of words walk the list. -/
instance (priority := high) (p : W → Prop) [DecidablePred p] (l : List W) : Decidable (∀ x ∈ l, p x) := l.decidableBAll p
def num (n : Nat) : W := .ofNat 256 n
/-- The product in GF(2)[x] / (x^n + p); mul has x^256 + x^10 + x^5 + x^2 + 1. -/
def gmul {n : Nat} (p a b : BitVec n) : BitVec n := (List.range n).foldr (fun i r =>
  (r <<< 1 ^^^ if r.msb then p else 0) ^^^ if b.getLsbD i then a else 0) 0
def mul : W → W → W := gmul 0x425
/-- The word with its bytes reversed (limbs are read so). -/
def swap (x : W) : W := (BitVec.ofBoolListLE ((List.range 256).map fun i => x.getLsbD (i ^^^ 248))).setWidth 256
/-- hd is hashed in the link only; jn, bn, bk, bt the history with builders; zeta, z2 tests by coins. -/
inductive Tag
  | pol | kd | kl | kn | hv | ak | pk | cm | pad | fb | mk | nf | sp | ou | rk | fm | fcw | dg | fee | au | af | c0 | c | msg | sg | wk
  | list | nd | ch | em | jn | bn | wd | s0 | sq | st | ep | bk | bt | zeta | z2 | be | prf | acts | memo | rest | bundle | txid | sigh
  | cg | on | hd | rl | rn | tin | tout | own | tsig | ys | yf | yl | ez | zb | wf | id | ow
  deriving DecidableEq, Repr
/-- A call is a tag and a list: the byte framing has to bind both, the length too. -/
abbrev Call := Tag × List W
/-- The hash and the signature test (scheme, key, message, signature) are ANY functions. -/
structure Env where (H : Call → W) (vf : Nat → Str → W → Str → Bool)
/-- A program reaches the hash and the signature test only through these constructors. -/
inductive Pg (α : Type)
  | done (a : α) | fail | ask (c : Call) (k : W → Pg α) | sig (a : Nat) (key : Str) (m : W) (g : Str) (k : Pg α) | say (l r : List W) (k : Pg α)
/-- What a run leaves: calls, signatures tested, pairs of lists whose products were found equal. -/
inductive Ev | call (c : Call) | sig (a : Nat) (key : Str) (m : W) | same (l r : List W) deriving DecidableEq
namespace Pg
variable {α β : Type} (E : Env)
def bind : Pg α → (α → Pg β) → Pg β
  | done a, f => f a | fail, _ => fail | ask c k, f => ask c fun w => (k w).bind f
  | sig a y m g k, f => sig a y m g (k.bind f) | say l r k, f => say l r (k.bind f)
instance : Monad Pg where pure := done; bind := bind
def run : Pg α → Option α
  | done a => some a | fail => none | ask c k => (k (E.H c)).run
  | sig a y m g k => if E.vf a y m g then k.run else none | say _ _ k => k.run
def log : Pg α → List Ev
  | done _ => [] | fail => [] | ask c k => .call c :: (k (E.H c)).log
  | sig a y m g k => if E.vf a y m g then .sig a y m :: k.log else [] | say l r k => .same l r :: k.log
end Pg
def h (t : Tag) (l : List W) : Pg W := .ask (t, l) .done
def need (p : Prop) [Decidable p] : Pg Unit := if p then .done () else .fail
def get {α : Type} : Option α → Pg α | some a => .done a | none => .fail
end PrimeDesign
