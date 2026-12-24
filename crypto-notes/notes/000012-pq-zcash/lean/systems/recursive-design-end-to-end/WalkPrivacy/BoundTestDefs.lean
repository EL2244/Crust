import WalkPrivacy.GameDefs
import Ledger.ToyRuns
/-! Tests for the bound between the two sides on the toy ledger. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ}
/-- an adversary of the ledger model as one on bytes that ignores objects -/
def lift {Ans : Type} : AdvBox U → AdvB U Unit Ans
  | .out b => .out b
  | .move m k => .move m () fun r _ => lift (k r)
  | .boxV x y D k => .wit x y D (lift k)
  | _ => .out false
/-- at most d moves, and clear values of mints -/
def Moves : AdvBox U → ℕ → Prop
  | .out _, _ => True
  | .move _ k, d => 0 < d ∧ ∀ r, Moves (k r) (d - 1)
  | .boxV _ _ _ k, d => Moves k d
  | _, _ => False
def toyE : Env 2 ℕ := envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
/-- a form that no wallet made, with input id and first action word v -/
def foreign (id v : ℕ) : Form := ⟨⟨1, 0, id, [], [], [11]⟩, 0, 0, [(v, 13)], 0, 14⟩
/-- A deposit X; then a plan that spends its change (side 1) or its output (side 0), released as Y at epoch 0 and
fee 1 and as Y' at epoch 1 and fee 2; then k. -/
def start (k : Form → Form → Form → AdvBox 2) : AdvBox 2 :=
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 30)], .addr 1 2, 10, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
    else (0, ⟨[], [(.addr 0 1, 30)], .addr 1 5, 10, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)) fun _ =>
  .move (.release 0 [] 0 1) fun
    | .form X _ =>
      .move (.plan fun s => if s then (1, ⟨[(2, .change 0 1)], [(.addr 0 0, 4)], .addr 1 4, 5, 2, 0, 0, [], 9, []⟩, .fresh 1)
        else (0, ⟨[(1, .out 0 0)], [(.addr 1 0, 24)], .addr 0 2, 6, 3, 0, 0, [], 8, []⟩, .fresh 1)) fun _ =>
      .move (.release 1 [[X]] 1 1) fun
        | .form Y _ => .move (.release 1 [[X], [], [], []] 4 2) fun
          | .form Y' _ => k X Y Y'
          | _ => .out false
        | _ => .out false
    | _ => .out false
/-- test credit of the notes a on the chain X, then f; true iff the wallet answers b -/
def credit (b : ℕ) (a : Bool → Fin 2 × ℕ × NoteName) (f : Form → Form → Form) : AdvBox 2 := start fun X Y Y' =>
  .move (.credit fun s => ((a s).1, (a s).2.1, (a s).2.2, [[X], [f Y Y']])) fun
    | .words [v] => .out (v = b)
    | _ => .out false
/-- the change of the second plan at a fee; its output; its input -/
def chg (fee : ℕ) (s : Bool) : Fin 2 × ℕ × NoteName := if s then (1, 4, .change 1 fee) else (0, 2, .change 1 fee)
def paid (s : Bool) : Fin 2 × ℕ × NoteName := if s then (0, 0, .out 1 0) else (1, 0, .out 1 0)
def used (s : Bool) : Fin 2 × ℕ × NoteName := if s then (1, 2, .change 0 1) else (0, 1, .out 0 0)
/-- a remix: epoch and action words of Y, fee and change of Y' -/
def remix (Y Y' : Form) : Form := {Y with fee := Y'.fee, cms := Y'.cms}
def mintOf (cm : ℕ) : Form := ⟨⟨0, 0, 6, [], [], []⟩, 0, 0, [], 0, cm⟩
/-- show an address, mint to it, hand over the calls D, test credit of the written note; true iff the answer is b -/
def minted (b : ℕ) (handed : Bool) : AdvBox 2 := .move (.address fun s => (if s then 1 else 0, 4)) fun
  | .words [pk] => let κ := ToySizeRuns.H .own [7, pk]; let cm := ToySizeRuns.H .cm [κ, 8, 9]
    .boxV ⟨0, 0, 0, cm, cm, [], none, none⟩ default (if handed then [(.cm, [κ, 8, 9])] else []) <|
    .move (.credit fun s => (if s then 1 else 0, 4, .plain ⟨pk, 9, 8, 7⟩, [[mintOf cm]])) fun
      | .words [v] => .out (v = b)
      | _ => .out false
  | _ => .out false
/-- no named chain holds a mint -/
def NoMint {Bk Ans : Type} : AdvB U Bk Ans → Prop
  | .out _ => True | .wit _ _ _ k => NoMint k
  | .move m _ k => (∀ Y ∈ m.chains.flatten.flatten, Y.pairs ≠ []) ∧ ∀ r a, NoMint (k r a)
/-- the output, or none at a halt -/
def End.code {Bk : Type} : End U Bk → Option Bool | .bit b => some b | _ => none
end WalkPrivacy
