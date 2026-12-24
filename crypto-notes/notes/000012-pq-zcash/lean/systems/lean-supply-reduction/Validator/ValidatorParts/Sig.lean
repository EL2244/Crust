import Validator.Spec
/-! What a validator shows of itself. It is compiled, strict code: a report is computed in full before it accepts. -/
namespace ByteValidator
/-- The blocks of a point that are real calls, all different (Apart). Reals says that V reads no other. -/
def blocks (p : Pt) : Nat :=
  if p.length ≠ 128 then 0 else if p[0]! < 32 then if p[1]! < 2 then 1 else if val ((p.drop 4).take 4) = 0 then 512 else 0
  else if p[5]! ≠ 2 then 1 else if p[7]! = 0 then 256 else 0
def Apart : Prop := ∀ p p' j j', j < blocks p → j' < blocks p' → call p j = call p' j' → p = p' ∧ j = j'
/-- A seal's first tree: its root, n columns of w words, rows of 2^lm H coefficients, cells in runs of 2^g; ctx is what pass reads. -/
structure Seal where
  root : Str
  (n w lm H g : Nat)
  ctx : List F
/-- Up to eight groups proved on common coins: the seven round points, the calls that each derives from, the places opened;
ctx is what keep reads. -/
structure Octet where
  pts : List Pt
  deps : List (List Pt)
  groups : Nat
  places : List Nat
  ctx : Str
structure Report where
  seals : List Seal
  octets : List Octet
/-- V's own coins, for the test of its files. -/
abbrev Coin := Fin (2 ^ 26) → F
/-- run accepts a list of blocks (some) on the answers of G that were asked. pass and keep are V's tests of ONE column at
one place: of a seal of one level; of a group, given its messages 2 and 7. They see no log. Four bases of F are used: symbols and
points of groups (16 each), words and points of seals (128, 26). -/
structure Validator where
  Files : Type
  run : Cfg → Files → Coin → Log → List Str → Option Report
  pass : Seal → Nat → Str → Bool
  keep : Files → Octet → Str → Str → Nat → Str → Bool
  (ze wt tf om : List F)
end ByteValidator
