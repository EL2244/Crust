import WalkPrivacy.BoundTestDefs
/-! Remixes on the toy ledger: definitions. -/
namespace WalkPrivacy
open PrunedLedger
def depositPair : Pair 2 := .plan fun s =>
  if s then (1, ⟨[], [(.addr 1 3, 30)], .addr 1 2, 10, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
  else (0, ⟨[], [(.addr 0 1, 30)], .addr 1 5, 10, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)
/-- true iff the notes a are credited on ch -/
def asks (a : Bool → Fin 2 × ℕ × NoteName) (ch : Chain) : AdvBox 2 :=
  .move (.credit fun s => ((a s).1, (a s).2.1, (a s).2.2, ch)) fun | .words [1] => .out true | _ => .out false
/-- the change is opened; the form released at fee 1 is mined at fee 2, with the change at value v -/
def raised (v : ℕ) : AdvBox 2 := .move depositPair fun _ => .move (.opn 0 none 1) fun
  | .words [pk, _, ψ, rcm] => .move (.release 0 [] 0 1) fun
    | .form Y _ => asks (fun s => (1, if s then 2 else 5, .change 0 2))
        [[{Y with fee := 2, cms := ToySizeRuns.H .cm [ToySizeRuns.H .own [rcm, pk], ψ, v]}]]
    | _ => .out false
  | _ => .out false
/-- X, then a plan q released as Y at epoch 0, a nullifier of epoch 2 listed, and f mined at epoch 1 -/
def later (q : Bool → Fin 2 × Ask 2 × ZName) (f : Form → ℕ → List (ℕ × ℕ)) : AdvBox 2 := .move depositPair fun _ =>
  .move (.release 0 [] 0 1) fun
  | .form X _ => .move (.plan q) fun _ => .move (.release 1 [[X]] 1 1) fun
    | .form Y _ => .move (.list used 2) fun
      | .words [_, nf] => asks (chg 1) [[X], [], [], [], [{Y with ℓ := 4, e := 1, pairs := f Y nf}]]
      | _ => .out false
    | _ => .out false
  | _ => .out false
/-- sweepBoth: one spend on both sides; mixed: one spend on side 1 against one output on side 0 -/
def sweepBoth (s : Bool) : Fin 2 × Ask 2 × ZName :=
  if s then (1, ⟨[(2, .change 0 1)], [], .addr 1 4, 9, 2, 0, 0, [], 9, []⟩, .fresh 1)
  else (0, ⟨[(1, .out 0 0)], [], .addr 0 2, 30, 3, 0, 0, [], 8, []⟩, .fresh 1)
def mixed (s : Bool) : Fin 2 × Ask 2 × ZName :=
  if s then (1, ⟨[(2, .change 0 1)], [], .addr 1 4, 19, 2, -10, 78, [], 9, []⟩, .fresh 1)
  else (0, ⟨[], [(.addr 1 0, 4)], .addr 0 2, 6, 3, -10, 78, [], 8, []⟩, .fresh 1)
end WalkPrivacy
