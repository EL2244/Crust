import PrunedLedger.ForgeryGame
/-! Requests to devices, and forged backing. -/
namespace PrunedLedger.M.ForgeryGame
set_option synthInstance.maxSize 8000
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) {U n : Nat} {X Y : Type} [DecidableEq X]
  [DecidableEq Y] (enc : X ⊕ Y → List Nat) (tg : Press → X → Y)
def eo (x : Eff Nat) : Bool := (T.rowOf x).file = .Eo
def Key.pair (k : Key) : Nat × Nat := (pub H S false (k.sec false), pub H S true (k.sec true))
/-- a request: the run, its tag, and the word η' for the blind of a token -/
structure Rq where (R : Press) (tag η : Nat)
/-- the failing instance of NoForg -/
def Forged (runs : List Press) (k : Nat × Nat) (y : Eff Nat) (e : Ev) (j m i : Nat) : Prop :=
  let f := (T.rowOf y).file
  BacksAt H S G f y e k j m i ∧ ¬ ∃ R ∈ runs, f.reads R.key = f.reads k ∧
    R.gives T H = if f = .Eo then (true, y.s H m) else (false, (e.a m).msg H (y.tx H))
end PrunedLedger.M.ForgeryGame
