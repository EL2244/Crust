import PrunedLedger.StepBox
import PrunedLedger.HidingCorollary
/-! Under Eo: two releases at different anchors, cuts, a lift, a merge and a mint; then a credit on the merged stamp -/
namespace PrunedLedger.M.ToyReleases
open PrunedLedger.ToySizeRuns
def r : Row := ⟨0, 1, 2, 5, 6, 4, .Eo, 2, 2, []⟩
def T : Table := ⟨P, 1, [r]⟩
def Z := LedgerResults.toy .Eo 2
def depositPair (id : Nat) : Pair 2 := .plan fun s =>
  if s then (1, ⟨[], [(.addr 1 3, 7)], .addr 0 2, 3, 2, -10, id, [1], 9, []⟩, .fresh id)
  else (0, ⟨[], [(.addr 0 1, 5)], .addr 0 2, 5, 3, -10, id, [1], 8, []⟩, .fresh id)
def c1 : Chain := [[(mint H 4 9 6).toForm]]
def D1 : List Call := anCalls T H c1 ++ [(.mint, [9]), (.cm, [4, H .mint [9], 6])]
def lift : Lift := ⟨an T H c1 0, 0, rt P H c1, hist P H c1, sibs (H .spn) 2 [an T H c1 0] 0 ++ [(true, 0)]⟩
def os : Reply → List Nat | .words l => l | _ => []
/-- l are the lifts given, f changes the first form in the block; a stop outputs false -/
def adv (l : List Lift) (f : Form → Form) : AdvStep 2 :=
  .move (depositPair 7) ⟨[], []⟩ [] fun o => .move (depositPair 8) ⟨[], []⟩ [] fun o' =>
  .move (.release 0 c1 0 1) ⟨[], [4]⟩ D1 fun
  | .form X a => .move (.release 1 c1 1 2) ⟨[], [4]⟩ [] fun
    | .form Y a' =>
      let u := word T H r X; let v := word T H r Y; let ch := c1 ++ [[f X, Y]]
      let d := fun Y : Form => H .dr [Y.eff.s H 0, Y.eff.cc 0]; let u := chain H 0 [u, d X]
      let st := Step.node a' [(u, a, l), (chain H 0 [v, d Y], a', [])] [.split false (H .ls [0, v]) (d Y), .split false 0 v,
        .join false u v, .join false (H .ls [u, v]) (d Y)] (chain H u [v, d Y])
      .put r (.root (0, X, a) (os o)) (rootCalls T H r [X] a ++ ccCalls (os o)) fun _ => .put r (.root (1, Y, a') (os o'))
        (rootCalls T H r [Y] a' ++ ccCalls (os o')) fun _ =>
      .put r (.step st) (st.calls T H 1 r) fun _ =>
      .move (.credit fun s => if s then (1, 3, .out 0 0, ch) else (0, 2, .change 1 2, ch)) ⟨[(1, [f X, Y])], [4]⟩
        (anCalls T H ch ++ rootCalls T H r [f X, Y] a') fun | .words [1] => .out true | _ => .out false
    | _ => .out false
  | _ => .out false
def ω : Hide.K Tag Nat → Nat | .atom i => 1000 + i | .call t a => H t a
def PR : Rows := ⟨P, fun _ => (2, 5, 4)⟩
def run (l : List Lift) (f : Form → Form) (s : Bool) : Bool := realStep PR T S 1 Z (fun _ v _ _ => v) (adv l f) s ω
/-! Evaluated: both sides run to the end; without the lift, or with a changed fee, the rule stops. -/
#guard ∀ s, run [lift] id s ∧ ¬ run [] id s ∧ ¬ run [lift] ({ · with fee := 0 }) s
end PrunedLedger.M.ToyReleases
