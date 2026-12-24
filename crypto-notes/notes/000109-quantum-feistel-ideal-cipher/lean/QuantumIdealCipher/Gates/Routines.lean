import QuantumIdealCipher.Gates.Traces
import QuantumIdealCipher.Programs.Store
import QuantumIdealCipher.Simulator.Complete

/-! # Storing entries and completing chains in polynomial time

These are the subroutines of the simulator that do not depend on the layout of its memory. Each proof unfolds the
routine, and the tactic `ptime` then follows the shape of its instructions. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
set_option linter.unusedSectionVars false
variable {α α' : Type} {e : α → Complexity.Tree} {e' : α' → Complexity.Tree} {σ τ : α → Shape} {C W E ι : α → Type}
  [∀ a, Coded (σ a).Tag] [∀ a, Coded (τ a).Tag] [∀ a, Coded (C a)] [∀ a, Coded (E a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, DecidableEq (W a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]
  {c : ∀ a, C a}

@[ptime] theorem PProgram.xorInto {reg : ∀ a, ι a → W a} {forms : ∀ a, E a → C a → ι a → Form (W a)}
    (hW : Listed e W) (hr : PTime e reg) (hf : PTime (ext (ext e E) fun x => C x.1) fun x => forms x.1.1 x.1.2 x.2) :
    PProgram e fun a => (Program.xorInto (reg a) (forms a) : Program (σ a) _ _ _) := by
  have := hr.listed
  have rows : PTime (ext (ext e E) fun x => C x.1)
      fun x w => Form.reg w + ∑ k, if reg x.1.1 k = w then forms x.1.1 x.1.2 x.2 k else 0 := by ptime
  exact .assign rows rows

@[ptime] theorem PProgram.askAll {l : ∀ a, List (ι a)} {reg : ∀ a, ι a × Fin (σ a).width → W a}
    {point : ∀ a, E a → C a → ι a → Option (Point (σ a) (Form (W a)))}
    (hι : Listed e ι) (hσ : PShape e σ) (hl : PTime e l) (hr : PTime e reg)
    (hp : PTime (ext (ext (ext e E) fun x => C x.1) fun x => ι x.1.1) fun x => point x.1.1.1 x.1.1.2 x.1.2 x.2) :
    PProgram e fun a => Program.askAll (l a) (point a) (reg a) := by
  unfold Program.askAll
  ptime

/-! ## Looking up an entry -/

/-- The tags of the slots, and the registers that make up their words, are found in polynomial time. -/
structure PSlots (e : α → Complexity.Tree) (S : ∀ a, Slots (τ a) (C a) (W a) (ι a)) : Prop where
  tags : PTime (ext e C) fun x => (S x.1).tag x.2
  words : PTime (ext e C) fun x => (S x.1).word x.2

section
variable {S : ∀ a, Slots (τ a) (C a) (W a) (ι a)}

theorem PSlots.pull (h : PSlots e S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PSlots e' fun a => S (φ a) :=
  ⟨h.tags.pull _ (hφ.ext_map C), h.words.pull _ (hφ.ext_map C)⟩

@[ptime] theorem PSlots.tag (h : PSlots e S) (hc : PTime e c) : PTime e fun a => (S a).tag (c a) :=
  h.tags.pull _ hc.ptree_ext

@[ptime] theorem PSlots.word (h : PSlots e S) (hc : PTime e c) : PTime e fun a => (S a).word (c a) :=
  h.words.pull _ hc.ptree_ext

@[ptime] theorem PSlots.lookUpOrDraw {point : ∀ a, E a → Point (τ a) (Form (W a))} {l : ∀ a, Fin (τ a).width}
    {target : ∀ a, W a} (h : PSlots e S) (hτ : PShape e τ) (hι : Listed e ι) (hW : Listed e W)
    (hp : PTime (ext e E) fun x => point x.1 x.2) (hl : PTime e l) (ht : PTime e target) :
    PProgram e fun a => ((S a).lookUpOrDraw (point a) (l a) (target a) : Program (σ a) _ _ _) := by
  have := Stored.of_listed hι
  simp only [Slots.lookUpOrDraw]
  ptime

/-! ## Storing entries in a table -/

variable {s : α → ℕ} {T : ∀ a, TableAt (τ a) (s a) (C a) (W a)}

/-- The labels of the table are read and written, and its cells are found, in polynomial time. -/
structure PTable (e : α → Complexity.Tree) (T : ∀ a, TableAt (τ a) (s a) (C a) (W a)) : Prop where
  get : PTime (ext e C) fun x => (T x.1).get x.2
  set : PTime (ext (ext e C) fun x => Labels (τ x.1) (s x.1)) fun x => (T x.1.1).set x.1.2 x.2
  cell : PTime e fun a => (T a).cell
  cell? : PTime e fun a => (T a).cell?

theorem PTable.pull (h : PTable e T) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PTable e' fun a => T (φ a) :=
  ⟨h.get.pull _ (hφ.ext_map C), h.set.pull _ ((hφ.ext_map C).ext_map fun x => Labels (τ x.1) (s x.1)),
    h.cell.pull φ hφ, h.cell?.pull φ hφ⟩

variable (hT : PTable e T) (hS : PSlots e S) (hτ : PShape e τ) (hs : PTime e s)
include hT hS hτ hs

@[ptime] theorem PTable.place {i : ∀ a, ι a} (hi : PTime e i) :
    PProgram e fun a => ((T a).place (S a) (i a) : Program (σ a) _ _ _) := by
  obtain ⟨_, _, _, cell?⟩ := hT
  have := cell?.listed
  unfold TableAt.place
  ptime

@[ptime] theorem PTable.add {i : ∀ a, ι a} (hi : PTime e i) :
    PProgram e fun a => ((T a).add (S a) (i a) : Program (σ a) _ _ (E a)) := by
  have ⟨_, _, _, cell?⟩ := hT
  have := cell?.listed
  unfold TableAt.add
  ptime

@[ptime] theorem PTable.store [∀ a, DecidableEq (ι a)] (hι : Listed e ι) :
    PProgram e fun a => ((T a).store (S a) : Program (σ a) _ _ (E a)) := by
  have := hT.cell?.listed
  simp only [TableAt.store]
  ptime

end

/-! ## Completing a chain -/

namespace PSlots
variable {net : α → Network} [∀ a, Coded (net a).Key] {S : ∀ a, Slots (net a).roundShape (C a) (W a) (ι a)}
  {reg : ∀ a, (net a).Coord → W a} {back : α → Bool} (h : PSlots e S)
include h

@[ptime] theorem round_tag (hc : PTime e c) : PTime e fun a => (S a).tag (c a) := h.tag hc

variable (hnet : PNetwork e net) (hι : Listed e ι) (hW : Listed e W) (hr : PTime e reg)
include hnet hι hW hr

@[ptime] theorem step {i : ∀ a, Fin (net a).r} (hb : PTime e back) (hi : PTime e i) :
    PProgram e fun a => ((S a).step (reg a) (back a) (i a) : Program (σ a) _ _ _) := by
  have : PTime e fun a => (net a).farCoord (back a) (i a) := .some (.finMk (by unfold Network.far; ptime))
  simp only [Slots.step]
  ptime

@[ptime] theorem walk (hb : PTime e back) :
    PProgram e fun a => ((S a).walk (reg a) (back a) : Program (σ a) _ _ _) := by
  simp only [Slots.walk]
  ptime

omit h hι in
@[ptime] theorem cross (hb : PTime e back) : PProgram e fun a => (cross (reg a) (back a) : Program _ (C a) _ _) := by
  unfold QuantumIdealCipher.cross Network.outer
  ptime

@[ptime] theorem complete : PProgram e fun a => (S a).complete (reg a) := by
  unfold Slots.complete
  ptime

end PSlots
end QuantumIdealCipher
