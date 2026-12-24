import RamLinearTime.Replay.Script
import Shared.Complexity.WordRAM.CompileExpr

/-! # The replayer

This is the program of Sections 6.1 and 6.2, in the shared structured language. Between the brackets `⟪ ⟫` stands any Lean expression
that takes constant time, in terms of the script `D`, the variables `var` and the arrays `arr`. -/

noncomputable section

namespace RamLinearTime.Replay

open Complexity.WordRAM
open Compile (address)

inductive Name
  | block | packet | slot | term | record | step | time | state | cell | found | left
  | memory | count | buffer | log
deriving DecidableEq

/-- A way to read a script from the input. -/
structure Reader where
  script : List ℕ → Script
  atHand : Script.AtHand (expressions Name) fun s => script s.input

theorem input_atHand : (expressions Name).List fun s => s.input :=
  ⟨⟨.length, fun _ => rfl⟩, fun _ ⟨e, value⟩ => ⟨.input e, fun s => by rw [Expr.eval, value]⟩⟩

theorem var_atHand (v : Name) : (expressions Name).Num fun s => s.var v := ⟨.var v, fun _ => rfl⟩

theorem arr_atHand (a : Name) {i : State Name → ℕ} : (expressions Name).Num i → (expressions Name).Num fun s => s.arr a (i s) :=
  fun ⟨e, value⟩ => ⟨.get a e, fun s => by rw [Expr.eval, value]⟩

theorem address_atHand {α : Type} {C : ConstTime α} {e f : α → ℕ} (he : C.Num e) (hf : C.Num f) :
    C.Num fun a => address (e a) (f a) := by
  unfold address
  const_time

namespace Reader

open Script.AtHand in
attribute [local const_time_rule] machine goal base blocks blockLength names rerun start tag inbox coded terms
attribute [local const_time_rule] atHand var_atHand arr_atHand address_atHand

variable (R : Reader)

/-- An expression with a given value. -/
def expr (f : Script → (Name → ℕ) → (Name → ℕ → ℕ) → ℕ) (h : (expressions Name).Num fun s => f (R.script s.input) s.var s.arr) :
    Expr Name := h.choose

@[simp] theorem eval_expr (f h) (s : State Name) : (R.expr f h).eval s = f (R.script s.input) s.var s.arr := h.choose_spec s

set_option hygiene false in
local macro "⟪" e:term "⟫" : term => `(R.expr (fun D var arr => $e) (by beta_reduce; const_time))

/-- Recover one record of a packet, by cancelling the other terms of its XOR. -/
def cancel : Cmd Name :=
  .set .record ⟪D.coded (var .packet) (var .slot)⟫ ;;
  .for .term ⟪(D.terms (var .packet)).length⟫
    (.set .record ⟪var .record ^^^ arr .buffer (address ((D.terms (var .packet)).getD (var .term) 0) (var .slot))⟫)

/-- Enter the records that the block receives in one packet into the table. -/
def receivePacket : Cmd Name :=
  .for .slot ⟪D.inbox (var .block) (var .packet)⟫ (R.cancel ;; .put .memory ⟪var .record / D.base⟫ ⟪var .record % D.base⟫)

/-- Enter all the records that the block receives. -/
def receive : Cmd Name := .for .packet ⟪D.names⟫ R.receivePacket

/-- Rerun one step on the table, and append its record to the packet that its tag names. -/
def runStep : Cmd Name :=
  .set .time ⟪var .block * D.blockLength + var .step⟫ ;;
  .set .cell ⟪D.machine.address (var .time) (var .state)⟫ ;;
  .set .found ⟪arr .memory (var .cell)⟫ ;;
  .set .left ⟪D.machine.store (var .time) (var .state) (var .found)⟫ ;;
  .put .memory ⟪var .cell⟫ ⟪var .left⟫ ;;
  .put .log ⟪var .time⟫ ⟪var .state + D.base * var .found⟫ ;;
  .set .state ⟪D.machine.next (var .time) (var .state) (var .found)⟫ ;;
  .set .packet ⟪D.tag (var .time)⟫ ;;
  .put .buffer ⟪address (var .packet) (arr .count (var .packet))⟫ ⟪var .left + D.base * var .cell⟫ ;;
  .put .count ⟪var .packet⟫ ⟪arr .count (var .packet) + 1⟫

/-- Rerun the block from the state that the script gives. -/
def runBlock : Cmd Name := .set .state ⟪D.start (var .block)⟫ ;; .for .step ⟪D.blockLength⟫ R.runStep

/-- Rerun the blocks that the script asks for, in the order of time. -/
def runAll : Cmd Name := .for .block ⟪D.blocks⟫ (.ite ⟪D.rerun (var .block)⟫ (R.receive ;; R.runBlock) .skip)

def replay : Cmd Name := R.runAll ;; .print ⟪arr .log D.goal⟫

end Reader

end RamLinearTime.Replay
