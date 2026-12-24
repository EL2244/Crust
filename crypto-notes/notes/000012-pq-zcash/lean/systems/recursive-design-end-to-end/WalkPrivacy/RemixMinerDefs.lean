import WalkPrivacy.BoundTestDefs
/-! An adversary that mines a remix, which is a released plan proved again at another epoch or fee: definitions. -/
namespace WalkPrivacy
open PrunedLedger
/-- a plan on a transparent input, released at epoch 0 and mined at epoch 1; true iff the output is credited -/
def mixer : AdvBox 2 :=
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 30)], .addr 1 2, 10, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
    else (0, ⟨[], [(.addr 0 1, 30)], .addr 1 5, 10, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)) fun
  | .words _ => .move (.release 0 [] 0 1) fun
    | .form Y _ => .move (.credit fun s => (if s then 1 else 0, if s then 3 else 1, .out 0 0,
        [[], [], [], [], [{Y with ℓ := 4, e := Y.e + 1}]])) fun
      | .words [1] => .out true
      | _ => .out false
    | _ => .out false
  | _ => .out false
end WalkPrivacy
