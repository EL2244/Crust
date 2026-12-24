import ThreeXors.PublicKeys.PathHiding.SimulationFromSiblings
import Foundations.PolyTime.Bits.Renaming

/-! # Tree programs in polynomial time

`Computed` says that a family of tree programs, encodings or simulators runs in polynomial time. Then so do the states
at nodes, the outputs at leaves, the co-paths, the punctured form, and the simulator that comes from an encoding of the
punctured form (`Encoding.Computed.simulated`). -/

open scoped Classical

noncomputable section

namespace Pke.Path

open Unif

universe u

variable {α : Type u} {e : α → Unif.Tree} {St Out R E : α → Type} {d : α → ℕ} [∀ a, Coded (St a)] [∀ a, Coded (Out a)]
  [∀ a, Coded (R a)] [∀ a, Coded (E a)]

/-- Both maps of the programs, transition and output, are polynomial-time computable. -/
structure Program.Computed (e : α → Unif.Tree) (P : ∀ a, Program (St a) (Out a)) : Prop where
  next : PTime (ext e fun a => St a × F2) fun p => (P p.1).next p.2.1 p.2.2
  out : PTime (ext e St) fun p => (P p.1).out p.2

/-- Both the encoder and the reader run in polynomial time. -/
structure Encoding.Computed (e : α → Unif.Tree) (B : ∀ a, Encoding (St a) (Out a) (R a) (E a) (d a)) : Prop where
  enc : PTime (ext e fun a => St a × R a) fun p => (B p.1).enc p.2.1 p.2.2
  read : PTime (ext e fun a => E a × V (d a)) fun p => (B p.1).read p.2.1 p.2.2

/-- The encoder, the reader and the simulator all run in polynomial time. -/
structure Simulated.Computed (e : α → Unif.Tree) (B : ∀ a, Simulated (St a) (Out a) (R a) (E a) (d a)) : Prop
    extends Encoding.Computed e fun a => (B a).toEncoding where
  sim : PTime (ext e fun a => V (d a) × (Fin (d a) → St a) × Out a × R a) fun p =>
    (B p.1).sim p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

variable {P : ∀ a, Program (St a) (Out a)}

/-- The state at a node is computed in polynomial time, provided that all states have polynomial length. -/
theorem Program.Computed.node (h : Program.Computed e P) (hSt : Bounded e St) :
    PTime (ext e fun a => St a × List F2) fun p => (P p.1).node p.2.1 p.2.2 := by
  have := h.next
  unfold Program.node treeLeaf
  ptime

theorem Program.Computed.value (h : Program.Computed e P) (hSt : Bounded e St) (hd : PTime e d) :
    PTime (ext e fun a => St a × V (d a)) fun p => (P p.1).value p.2.1 p.2.2 := by
  have := h.node hSt
  have := h.out
  unfold Program.value
  ptime

@[ptime] theorem ptime_leave {z : ∀ a, V (d a)} {i : ∀ a, Fin (d a)} (hz : PTime e z) (hi : PTime e i) :
    PTime e fun a => leave (z a) (i a) := by
  have := PTime.of_listed_fin hz.listed
  unfold leave
  ptime

/-- A co-path is computed in polynomial time. -/
theorem Program.Computed.leaving (h : Program.Computed e P) (hSt : Bounded e St) (hd : PTime e d) :
    PTime (ext e fun a => St a × V (d a)) fun p => (P p.1).leaving p.2.1 p.2.2 := by
  have := h.node hSt
  unfold Program.leaving
  ptime

@[ptime] theorem ptime_shiftIn {v : ∀ a, Fin (d a) → St a} {b : ∀ a, St a} (hv : PTime e v) (hb : PTime e b) :
    PTime e fun a => shiftIn (v a) (b a) := by
  have := PTime.of_listed_fin hv.listed
  unfold shiftIn
  ptime

@[ptime] theorem ptime_first [∀ a, Zero (St a)] {v : ∀ a, Fin (d a) → St a} (zero : PTime e fun a => (0 : St a))
    (hv : PTime e v) : PTime e fun a => first (v a) := by
  have := PTime.of_listed_fin hv.listed
  unfold first
  ptime

variable [∀ a, Zero (St a)] [∀ a, Zero (Out a)] (zero : PTime e fun a => (0 : St a))
  (zero' : PTime e fun a => (0 : Out a)) (hd : PTime e d)
include zero zero' hd

@[ptime] theorem ptime_whole {x : ∀ a, St a} (hx : PTime e x) :
    PTime e fun a => (whole (x a) : Cut (St a) (Out a) (d a)) := by
  have : PTime e fun a => (0 : Fin (d a) → St a) := .lam (.fin hd) zero.weaken
  unfold whole
  ptime

omit [∀ a, Zero (Out a)] zero' hd in
@[ptime] theorem ptime_cut {z : ∀ a, V (d a)} {L : ∀ a, Fin (d a) → St a} {o : ∀ a, Out a} (hz : PTime e z)
    (hL : PTime e L) (ho : PTime e o) : PTime e fun a => cut (z a) (L a) (o a) := by
  unfold cut
  ptime

/-- The punctured form of a polynomial-time program runs in polynomial time. -/
theorem Program.Computed.punctured (h : Program.Computed e P) :
    Program.Computed e fun a => (P a).punctured (d a) := by
  cases h
  unfold Program.punctured
  constructor <;> ptime

theorem Program.Computed.inner (h : Program.Computed e P) (hSt : Bounded e St) (hOut : Bounded e Out) :
    PTime (ext e fun a => Cut (St a) (Out a) (d a) × List F2) fun p => (P p.1).inner p.2.1 p.2.2 :=
  ((h.punctured zero zero' hd).node (by ptime)).snd.snd.snd.snd

/-- A polynomial-time encoding of the punctured form gives a polynomial-time encoder and simulator. -/
theorem Encoding.Computed.simulated {B : ∀ a, Encoding (Cut (St a) (Out a) (d a)) (Out a) (R a) (E a) (d a)}
    (h : Encoding.Computed e B) : Simulated.Computed e fun a => (B a).simulated := by
  obtain ⟨enc, read⟩ := h
  unfold Encoding.simulated
  exact ⟨⟨by ptime, read⟩, by ptime⟩

end Pke.Path
