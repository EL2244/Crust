import MALowerBound.Background.OracleMachines
import Shared.Complexity.Machines.Simulation

/-!
# One step of an oracle machine is local

The input tape, the query tape and the work tapes are described in the same way, as cells numbered from 0 and one head.
A work tape is shifted by the space bound `s` for this purpose. What happens in one step depends only on the view of the
machine, which has finitely many values.
-/

noncomputable section

namespace MALowerBound.OracleMachine

open Complexity TuringMachine Classical

/-- The tapes of a machine. The output tape is also the query tape. -/
inductive Tape (M : OracleMachine)
  | input | output | work (k : Fin M.tapes)
  deriving Fintype

variable {M : OracleMachine}

instance : Coded M.Tape := .ofFinite _

/-- The cells of each tape, on the input `x`. -/
def cell (x : List Bool) (s : ℕ) (c : M.Config) : M.Tape → ℕ → Option Bool
  | .input, j => inputCell x j
  | .output, j => c.output[j]?
  | .work k, j => c.tape k (j - s)

/-- The position of each head. -/
def position (s : ℕ) (c : M.Config) : M.Tape → ℕ
  | .input => c.inputHead
  | .output => c.output.length
  | .work k => (c.head k + s).toNat

/-- A state, the symbols under the heads, and an answer of the oracle. -/
abbrev View (M : OracleMachine) : Type := Option (Fin M.states) × (M.Tape → Option Bool) × Bool

/-- The view of the machine in the configuration `c`. -/
def view (A : Lang) (x : List Bool) (s : ℕ) (c : M.Config) : M.View :=
  (c.state, fun τ => cell x s c τ (position s c τ), decide (c.output ∈ A))

namespace View

variable (v : M.View)

/-- What the machine does. In a query state, or once it has halted, it rewrites what it sees and moves no head. -/
def action : Action M.states M.tapes :=
  let actionIn (q : Option (Fin M.states)) := M.totalAction (q, v.2.1 .input, fun k => v.2.1 (.work k))
  match v.1.bind M.query with
  | some next => { actionIn none with next := some (next v.2.2) }
  | none => actionIn v.1

/-- The next state. -/
def state : Option (Fin M.states) := v.action.next

/-- Whether a tape is erased. -/
def erases (τ : M.Tape) : Bool := τ = .output ∧ (v.1.bind M.query).isSome

/-- The symbol that is written under each head. -/
def written : M.Tape → Option Bool
  | .input => v.2.1 .input
  | .output => v.action.print
  | .work k => v.action.write k

/-- How far each head tries to move. -/
def shift : M.Tape → ℤ
  | .input => v.action.inputMove.offset
  | .output => v.action.print.toList.length
  | .work k => (v.action.move k).offset

/-- Where a head goes from the position `h`, on an input of length `m`. -/
def moved (m : ℕ) (τ : M.Tape) (h : ℕ) : ℕ :=
  if v.erases τ then 0 else if τ = .input then min (h + v.shift τ).toNat (m + 1) else (h + v.shift τ).toNat

end View

variable {A : Lang} {x : List Bool} {s : ℕ} {c : M.Config}

/-- The configuration `c` on the input `x` fits in space `s`. -/
structure Fits (x : List Bool) (s : ℕ) (c : M.Config) : Prop where
  input : c.inputHead ≤ x.length + 1
  output : c.output.length ≤ s
  work : ∀ k, (c.head k).natAbs ≤ s

namespace Fits

variable (h : Fits x s c)
include h

theorem position_lt (τ : M.Tape) : position s c τ < x.length + 2 * s + 2 := by
  obtain ⟨_, _, work⟩ := h
  obtain _ | _ | k := τ <;> simp only [position]
  exacts [by omega, by omega, by have := work k; omega]

theorem stepWith_eq : M.stepWith A x c =
    let a := (view A x s c).action
    { state := a.next
      inputHead := min (c.inputHead + a.inputMove.offset).toNat (x.length + 1)
      tape := fun k i => if i = c.head k then a.write k else c.tape k i
      head := fun k => c.head k + (a.move k).offset
      output := if (view A x s c).erases .output then [] else c.output ++ a.print.toList } := by
  have back (k) : (((c.head k + s).toNat : ℕ) : ℤ) - s = c.head k := by have := h.work k; omega
  simp only [stepWith, View.action, View.erases, view, cell, position, back]
  obtain _ | next := c.state.bind M.query
  · simpa [Config.view] using step_eq h.input
  · simp [totalAction, Move.offset, h.input, funext_iff]

theorem state_step : (M.stepWith A x c).state = (view A x s c).state := by rw [h.stepWith_eq]; rfl

theorem position_step (τ : M.Tape) :
    position s (M.stepWith A x c) τ = (view A x s c).moved x.length τ (position s c τ) := by
  rw [h.stepWith_eq]
  generalize view A x s c = v
  obtain _ | _ | k := τ
  · simp [position, View.moved, View.erases, View.shift]
  · by_cases erased : v.erases .output <;> simp [position, View.moved, View.shift, erased]
    omega
  · have := h.work k
    simp only [position, View.moved, View.erases, View.shift, reduceCtorEq, false_and, decide_false, ite_false]
    omega

theorem cell_step (τ : M.Tape) (j : ℕ) : cell x s (M.stepWith A x c) τ j =
    if (view A x s c).erases τ then none
    else if j = position s c τ then (view A x s c).written τ else cell x s c τ j := by
  rw [h.stepWith_eq]
  obtain _ | _ | k := τ
  · by_cases here : j = c.inputHead <;> simp [cell, position, View.erases, View.written, view, here]
  · simp only [cell, position, View.written]
    cases (view A x s c).action.print <;> grind
  · have here : (j : ℤ) - s = c.head k ↔ j = (c.head k + s).toNat := by have := h.work k; omega
    simp [cell, position, View.erases, View.written, here]
    rfl

end Fits

end MALowerBound.OracleMachine
