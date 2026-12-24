import QuantumIdealCipher.Gates.Registers
import QuantumIdealCipher.Simulator.Recover

/-! # The simulator recovers its old table in polynomial time

We go through the routines of `Simulator/Detach` and `Simulator/Recover` in their order. The complete chains are listed
by trying all tuples of `r` cells, of which there are polynomially many because `r` is bounded. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Complexity
set_option synthInstance.maxSize 4096
variable {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {s n : α → ℕ}
  {E : α → Type} [∀ a, Coded (E a)] {c : ∀ a, Control (net a) (s a)} {place : ∀ a, Places (net a) (s a)}
  {back : α → Bool} (hnet : PNetwork e net) (hs : PTime e s)
include hnet

/-! ## Detaching the cipher -/

@[ptime] theorem ptrace_farEnd {V : α → Type} [∀ a, Coded (V a)] [∀ a, AddCommGroup (V a)]
    {answer : ∀ a, Fin (net a).d → V a} (hV : PAdd e V) (hb : PTime e back) (ha : PTime e answer) :
    PTrace e fun a => farEnd (back a) (answer a) := by
  unfold farEnd Network.outer
  ptime

@[ptime] theorem ptime_outerRound {second : α → Bool} (hb : PTime e back) (h : PTime e second) :
    PTime e fun a => outerRound (net a) (back a) (second a) := by
  unfold outerRound
  ptime

include hs

@[ptime] theorem ptime_newRound (hc : PTime e c) : PTime e fun a => newRound (c a) := by
  have := listed_reg hnet hs
  unfold newRound
  ptime

@[ptime] theorem pprogram_detach : PProgram e fun a => (detach : Routine (net a) (s a) _) := by
  have := listed_reg hnet hs
  have around {p q : ∀ a, Routine (net a) (s a) (Places (net a) (s a) × (Fin (s a) → Option Bool))}
      (hp : PProgram e p) (hq : PProgram e q) : PProgram e fun a => p a ;; q a ;; p a := hp.seq (hq.seq hp)
  apply around <;> ptime

@[ptime] theorem ptime_onNew {u : ∀ a, Cells (net a).roundShape (s a) → F2} (hu : PTime e u) :
    PTime e fun a => onNew (u a) :=
  PTime.congr (f := fun a (w : Reg (net a) (s a)) =>
    w.elim (fun _ => 0) fun w => w.elim (fun _ => 0) fun w => w.elim (u a) fun _ => 0) (by ptime) fun _ => rfl

/-! ## Finding the free coordinates, and the entries to keep -/

omit hs in
@[ptime] theorem ptime_occurs {j : ∀ a, Fin (net a).r} (hn : PTime e n) (hj : PTime e j) :
    PTime e fun a => (net a).occurs (n a) (j a) := by
  unfold Network.occurs Trace.single
  ptime

@[ptime] theorem pprogram_findFree : PProgram e fun a => (findFree : Routine (net a) (s a) _) := by
  simp only [findFree, testFree, Network.detachFor]
  ptime

omit hs in
@[ptime] theorem pdec_keptRounds {free : ∀ a, Fin ((net a).r + (net a).d) → Bool} (hf : PTime e free)
    (hn : PTime e n) : PDec e fun a => keptRounds (free a) (n a) := by
  have arcs (a) (P : Arc (net a) → Prop) : (∀ x, P x) ↔ ∀ first last, P ⟨first, last⟩ :=
    ⟨fun h _ _ => h _, fun h _ => h _ _⟩
  have coordinate (a c) : (∃ h, free a ⟨c, h⟩ = true) ↔ ∃ i : Fin _, i.val = c ∧ free a i = true :=
    ⟨fun ⟨_, h⟩ => ⟨_, rfl, h⟩, by rintro ⟨i, rfl, h⟩; exact ⟨i.2, h⟩⟩
  simp only [keptRounds, Network.Keeps, arcs, coordinate, Arc.Short, Arc.Has, Arc.HasRound, Arc.Wraps]
  ptime

@[ptime] theorem pprogram_detachAll : PProgram e fun a => (detachAll : Routine (net a) (s a) _) := by
  simp only [detachAll, Network.detachKept]
  ptime

@[ptime] theorem ptime_isKept (hp : PTime e place) (hc : PTime e c) : PTime e fun a => isKept (place a) (c a) := by
  unfold isKept
  ptime

@[ptime] theorem ptime_leafTest (hp : PTime e place) (hc : PTime e c) :
    PTime e fun a => leafTest (place a) (c a) := by
  unfold leafTest Network.leafCoordinate
  ptime

@[ptime] theorem ptime_grow {Q : ∀ a, Fin (s a) → Bool} (hp : PTime e place) (hQ : PTime e Q) :
    PTime e fun a => grow (place a) (Q a) := by
  unfold grow Network.InWindow
  ptime

@[ptime] theorem pprogram_flagOld : PProgram e fun a => (flagOld : Routine (net a) (s a) _) := by
  simp only [flagOld]
  ptime

/-! ## Listing the complete chains -/

@[ptime] theorem ptime_places {tag : ∀ a, Fin (s a) → Option (net a).roundShape.Tag}
    {linked : ∀ a, Fin (s a) × Fin (s a) × Fin (s a) → Bool} (ht : PTime e tag) (hl : PTime e linked) :
    PTime e fun a => places (tag a) (linked a) := by
  obtain ⟨R, few⟩ := hnet.few
  have tuples : Listed e fun a => Fin (net a).r → Fin (s a) :=
    .fun_of_card_le (k := R) (by ptime) (by ptime) (by simpa using few)
  have chains : PTime e fun a => isChain (tag a) (linked a) := by
    unfold isChain
    ptime
  unfold places
  ptime

@[ptime] theorem pprogram_recover : PProgram e fun a => (recover : Routine (net a) (s a) (E a)) := by
  have := listed_reg hnet hs
  simp only [recover, link]
  ptime

end QuantumIdealCipher.Sim
