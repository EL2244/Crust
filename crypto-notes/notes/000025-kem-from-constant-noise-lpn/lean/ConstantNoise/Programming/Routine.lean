import ConstantNoise.Programming.Execution
import Shared.Complexity.Circuit.Boolean

/-!
# Routines

The solvers are not written in machine code. They are put together from *routines*: a routine is a mathematical
function `f : σ → α → Law (σ × β)` together with a proof that some piece of code computes it at a certain cost.

The input `α` and the output `β` lie on *wires*, which are single bits at fixed addresses. As in a circuit, they are
read and rearranged for free. The state `σ` consists of *tables*, which have address spaces of their own and are
changed in place.
-/

noncomputable section
namespace ConstantNoise
open Complexity

/-- The memory of a routine consists of its wires, which it keeps, and of the `room` that it releases in the end. -/
structure Cost where
  time : ℕ
  length : ℕ
  wires : ℕ
  room : ℕ

namespace Cost

/-- One after the other. The second routine uses the room of the first again. -/
instance : Add Cost := ⟨fun c d => ⟨c.time + d.time, c.length + d.length, c.wires + d.wires, max c.room d.room⟩⟩

instance : LE Cost := ⟨fun c d => c.time ≤ d.time ∧ c.length ≤ d.length ∧ c.wires ≤ d.wires ∧ c.room ≤ d.room⟩

/-- For a short computation only the time matters. Its text may be long enough for tables on 64 bits. -/
def ofTime (t : ℕ) : Cost := ⟨t, 2 ^ 66 * t, t, t⟩

variable (c d : Cost) (t : ℕ)

theorem le_iff {c d : Cost} :
    c ≤ d ↔ c.time ≤ d.time ∧ c.length ≤ d.length ∧ c.wires ≤ d.wires ∧ c.room ≤ d.room := Iff.rfl
@[simp] theorem add_time : (c + d).time = c.time + d.time := rfl
@[simp] theorem add_length : (c + d).length = c.length + d.length := rfl
@[simp] theorem add_wires : (c + d).wires = c.wires + d.wires := rfl
@[simp] theorem add_room : (c + d).room = max c.room d.room := rfl
@[simp] theorem ofTime_time : (ofTime t).time = t := rfl
@[simp] theorem ofTime_length : (ofTime t).length = 2 ^ 66 * t := by rw [ofTime]
@[simp] theorem ofTime_wires : (ofTime t).wires = t := rfl
@[simp] theorem ofTime_room : (ofTime t).room = t := rfl

end Cost

/-- Turn a goal about costs into arithmetic. -/
macro "unfold_costs" : tactic => `(tactic| simp only [Cost.le_iff, Cost.add_time, Cost.add_length, Cost.add_wires,
  Cost.add_room, Cost.ofTime_time, Cost.ofTime_length, Cost.ofTime_wires, Cost.ofTime_room])

/-- The contents of one address space. -/
abbrev Space : Type := List F2 → Tape

/-- How the values of `σ` are kept: in one address space for each slot, and only in the given cells. -/
class Store (σ : Type) where
  Slot : Type
  cells : Slot → List F2 → ℕ → Prop
  Holds : Source → (Slot → Space) → σ → Prop

export Store (Slot)

instance : Store Unit := ⟨Empty, Empty.elim, fun _ _ _ => True⟩

instance {σ τ : Type} [Store σ] [Store τ] : Store (σ × τ) :=
  ⟨Slot σ ⊕ Slot τ, Sum.elim Store.cells Store.cells,
    fun src M s => Store.Holds src (fun z => M (.inl z)) s.1 ∧ Store.Holds src (fun z => M (.inr z)) s.2⟩

/-- The wires are in address space 4, after the four arrays of the machine. -/
def Memory.wire (m : Memory) (i : ℕ) : F2 := (m ⟨4, [], i⟩).getD 0

def Memory.space (m : Memory) (z : ℕ) : Space := fun address i => (m ⟨z, address, i⟩).getD 0

def OnWires {α : Type} [Bits α] (place : Idx α → ℕ) (a : α) (m : Memory) : Prop := ∀ i, m.wire (place i) = bit i a

/-- The address spaces of the tables. Those from `free` on are not in use. -/
structure Layout (σ : Type) [Store σ] where
  space : Slot σ → ℕ
  free : ℕ
  injective : Function.Injective space
  range : ∀ z, 4 < space z ∧ space z < free
  four_lt : 4 < free

variable {σ α β : Type} [Store σ] [Bits α] [Bits β]

def Layout.Holds (lay : Layout σ) (src : Source) (s : σ) (m : Memory) : Prop :=
  Store.Holds src (fun z => m.space (lay.space z)) s

/-- The first two wires hold the constants, the tables hold `s`, and the answer array and the unused spaces are blank. -/
structure Layout.Ready (lay : Layout σ) (src : Source) (s : σ) (m : Memory) : Prop where
  constants : ∀ b : F2, m.wire b.val = b
  holds : lay.Holds src s m
  blank : ∀ p : Position, p.space = 2 ∨ lay.free ≤ p.space → m p = none

/-- A routine may change the tables, and `used` wires from `top` on. -/
def Layout.writable (lay : Layout σ) (top used : ℕ) : Set Position :=
  {p | (p.space = 4 ∧ p.address = [] ∧ top ≤ p.offset ∧ p.offset < top + used) ∨
    ∃ z, p.space = lay.space z ∧ Store.cells z p.address p.offset}

/-- The code from the line `start` up to the line `stop` computes `f`. -/
def Implements (P : Code) (lay : Layout σ) (W : Set Position) (room time start stop : ℕ) (input : Idx α → ℕ)
    (output : Idx β → ℕ) (f : σ → α → Law (σ × β)) : Prop :=
  ∀ src stack s a m, lay.Ready src s m → OnWires input a m →
    Leads src P W (stack.length + 1 + room) time (start :: stack) (stop :: stack) m (f s a) fun y m' =>
      lay.Holds src y.1 m' ∧ OnWires output y.2 m'

/-- An output wire is a constant, an input, or one of the routine's own. -/
def Available (input : Idx α → ℕ) (top used o : ℕ) : Prop := o < 2 ∨ (∃ i, input i = o) ∨ top ≤ o ∧ o < top + used

/-- A routine that may require something of the places of its input, and promise something of those of its output. -/
def RoutineOn (demands : (Idx α → ℕ) → Prop) (promises : (top used : ℕ) → (Idx β → ℕ) → Prop)
    (f : σ → α → Law (σ × β)) (c : Cost) : Prop :=
  ∀ (lay : Layout σ) (top start : ℕ) (input : Idx α → ℕ), 2 ≤ top → (∀ i, input i < top) → demands input →
    ∃ (code : Code) (used room : ℕ) (output : Idx β → ℕ),
      (code.length ≤ c.length ∧ used ≤ c.wires ∧ room ≤ c.room) ∧
      (∀ j, Available input top used (output j)) ∧ promises top used output ∧ ∀ P, At P start code →
        Implements P lay (lay.writable top used) room c.time start (start + code.length) input output f

/-- Wherever the input and the tables lie, some code computes `f` at the cost `c`. -/
def Routine (f : σ → α → Law (σ × β)) (c : Cost) : Prop := RoutineOn (fun _ => True) (fun _ _ _ => True) f c

/-- A routine without state. -/
def Procedure (f : α → Law β) (c : Cost) : Prop := Routine (fun (s : Unit) a => (f a).map fun b => (s, b)) c

/-! Short computations, with or without state and randomness. -/

def Performs (f : σ → α → Law (σ × β)) (time : ℕ) : Prop := Routine f (.ofTime time)

def Updates (f : σ → α → σ × β) (time : ℕ) : Prop := Performs (fun s a => .pure (f s a)) time

def Samples (f : α → Law β) (time : ℕ) : Prop := Procedure f (.ofTime time)

def Computes (f : α → β) (time : ℕ) : Prop := Samples (fun a => .pure (f a)) time

end ConstantNoise
