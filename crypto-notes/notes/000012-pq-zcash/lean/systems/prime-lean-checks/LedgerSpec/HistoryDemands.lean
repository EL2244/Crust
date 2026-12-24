import LedgerSpec.SetNames
/-! What the shared steps and the validator ask of history. -/
namespace PrimeDesign
/-- One whole epoch, between two boundary words. -/
structure Ext where (e : Nat) (lo hi : W) deriving DecidableEq
/-- St: the validator's state; seen: the anchors a stamp may name, with their epochs; tick takes a block's stamps as (name, words). Ob, Wt, step: objects,
witnesses, steps of builders. born w cm e0: epoch and anchor at which a note filed in e0 is new. lift moves an anchor inside its epoch. absent, member: a word
is not, is, filed in an epoch. head: type (1 or 7), integers, words of a leaf of a range. cross a e: the boundary word after a, into e.
room l R x: what Live asks of a word x tested against the words l of a closed epoch (R: a builder's word). An Option Ob is a child. -/
structure Hist where
  (St Ob Wt : Type)
  init : Pg St
  seen : St → List (Nat × W)
  tick : St → Nat → List (W × List W) → Pg St
  step : Wt → Option Ob → Option Ob → Pg Ob
  born : Wt → W → Nat → Pg (Nat × W)
  lift : Option Ob → Wt → W → Pg W
  head : Ob → Pg (List Nat × List W)
  cross : W → Nat → Pg W
  (absent member : Option Ob → Wt → W → Pg Ext)
  room : List W → W → W → Bool
end PrimeDesign
