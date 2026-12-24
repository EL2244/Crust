import NodeHiding.ByteGameTerms
import Ledger.ShortPairedPlays
/-! Tests of the byte-game bound on the toy ledger. -/
namespace NodeHiding
open PrunedLedger
variable {U : ℕ} (P : Params)
/-- an adversary of the ledger model as one on bytes that ignores objects -/
def lift {Ans : Type} : Adv2 U → AdvB U Unit Ans
  | .out b => .out b
  | .move m k => .move m () fun r _ => lift (k r)
  | _ => .out false
/-- at most d moves and nothing else -/
def Moves : Adv2 U → ℕ → Prop
  | .out _, _ => True
  | .move _ k, d => 0 < d ∧ ∀ r, Moves (k r) (d - 1)
  | _, _ => False
def toyE : Env 2 ℕ := envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
/-- a form that no wallet made, with first action word v -/
def foreign (v : ℕ) : Form := ⟨⟨1, 0, 5, [], [], [11]⟩, 0, 0, [(v, 13)], 0, 14⟩
/-- plan, open the output (or show an address), release Y, list a nullifier of the change, then k -/
def start (opened : Bool) (k : Form → ℕ → Adv2 2) : Adv2 2 :=
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 30)], .addr 1 2, 10, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
    else (0, ⟨[], [(.addr 0 1, 30)], .addr 1 5, 10, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)) fun _ =>
  .move (if opened then .opn 0 (some fun _ => 0) 0 else .address fun _ => (0, 9)) fun _ =>
  .move (.release 0 [] 0 1) fun
    | .form Y _ => .move (.list (fun s => (1, if s then 2 else 5, .change 0 1)) 0) fun
      | .words [_, nf] => k Y nf
      | _ => .out false
    | _ => .out false
/-- test credit on the chain of one form; true iff the game goes on -/
def goesOn (opened : Bool) (f : Form → ℕ → Form) : Adv2 2 := start opened fun Y nf =>
  .move (.credit fun s => (if s then 1 else 0, if s then 3 else 1, .out 0 0, [[f Y nf]])) fun _ => .out true
/-- a splice: the commitment of the output in a foreign form; side 0 tests the output, side 1 the change -/
def spliced : Adv2 2 := start false fun Y _ =>
  .move (.credit fun s => if s then (1, 2, .change 0 1, [[foreign (Y.shows.headD 0)]])
    else (0, 1, .out 0 0, [[foreign (Y.shows.headD 0)]])) fun
    | .words [1] => .out true
    | _ => .out false
end NodeHiding
