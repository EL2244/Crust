import QuantumIdealCipher.Gates.Routines
import QuantumIdealCipher.Simulator.Memory

/-! # The simulator's registers in polynomial time

The simulator has polynomially many word registers and a control register of polynomial length. We record, for the
tactic `ptime`, that the names of the registers and the parts of the control value are computed in polynomial time. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Complexity
set_option synthInstance.maxSize 4096
variable {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {s : α → ℕ}

/-! ## The control register -/

section Control
variable {c : ∀ a, Control (net a) (s a)} (hc : PTime e c)
include hc

@[ptime] theorem ptime_oldTag : PTime e fun a => (c a).oldTag := hc.fst.fst

@[ptime] theorem ptime_newTag : PTime e fun a => (c a).newTag := hc.snd.fst.fst

@[ptime] theorem ptime_asked : PTime e fun a => (c a).asked := hc.snd.snd.fst

@[ptime] theorem ptime_logKey : PTime e fun a => (c a).logKey := hc.snd.snd.snd.fst

@[ptime] theorem ptime_flag : PTime e fun a => (c a).flag := hc.snd.snd.snd.snd.fst

@[ptime] theorem ptime_free : PTime e fun a => (c a).free := hc.snd.snd.snd.snd.snd

@[ptime] theorem ptime_setAsked {x : ∀ a, Option (net a).roundShape.Request} (hx : PTime e x) :
    PTime e fun a => (c a).setAsked (x a) := by
  unfold Control.setAsked
  ptime

@[ptime] theorem ptime_setLogKey {x : ∀ a, Fin (s a) → Option (net a).Key} (hx : PTime e x) :
    PTime e fun a => (c a).setLogKey (x a) := by
  unfold Control.setLogKey
  ptime

@[ptime] theorem ptime_setFlag {x : ∀ a, Fin (s a) → Bool} (hx : PTime e x) :
    PTime e fun a => (c a).setFlag (x a) := by
  unfold Control.setFlag
  ptime

@[ptime] theorem ptime_setFree {x : ∀ a, Fin (s a) × Fin ((net a).r + (net a).d) → Bool} (hx : PTime e x) :
    PTime e fun a => (c a).setFree (x a) := by
  unfold Control.setFree
  ptime

end Control

/-! ## The word registers -/

variable (hnet : PNetwork e net) (hs : PTime e s)
include hnet hs

theorem stored_control : Stored e fun a => Control (net a) (s a) := by ptime

theorem listed_reg : Listed e fun a => Reg (net a) (s a) := by ptime

omit hs in
@[ptime] theorem ptime_port : PTime e fun a => Reg.port (net := net a) (s := s a) := by
  unfold Reg.port
  ptime

@[ptime] theorem ptime_old : PTime e fun a => Reg.old (net := net a) (s := s a) := by
  unfold Reg.old
  ptime

@[ptime] theorem ptime_new : PTime e fun a => Reg.new (net := net a) (s := s a) := by
  unfold Reg.new
  ptime

omit [∀ a, Coded (net a).Key] hnet hs in
@[ptime] theorem ptime_reply : PTime e fun a => Reg.reply (net := net a) (s := s a) := by
  unfold Reg.reply
  ptime

omit hs in
@[ptime] theorem ptime_log {j : ∀ a, Fin (s a)} (hj : PTime e j) : PTime e fun a => Reg.log (net := net a) (j a) := by
  unfold Reg.log
  ptime

@[ptime] theorem ptime_outer : PTime e fun a => Reg.outer (net := net a) (s := s a) := by
  unfold Reg.outer
  ptime

@[ptime] theorem ptime_far : PTime e fun a => Reg.far (net := net a) (s := s a) := by
  unfold Reg.far
  ptime

@[ptime] theorem ptable_old : PTable e fun a => oldTable (net := net a) (s := s a) := by
  constructor <;> dsimp only [oldTable] <;> ptime

@[ptime] theorem ptable_new : PTable e fun a => newTable (net := net a) (s := s a) := by
  constructor <;> dsimp only [newTable] <;> ptime

omit hs in
@[ptime] theorem ptime_queryPoint {V : α → Type} [∀ a, Coded (V a)] {request : ∀ a, (net a).roundShape.Request}
    {port : ∀ a, (net a).roundShape.Port → V a} (hr : PTime e request) (hp : PTime e port) :
    PTime e fun a => queryPoint (request a) (port a) :=
  ptime_point (σ := fun a => (net a).roundShape) hr.fst hr.snd (by ptime)

end QuantumIdealCipher.Sim
