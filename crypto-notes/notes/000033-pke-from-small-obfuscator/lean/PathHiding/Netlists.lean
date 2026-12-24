import PathHiding.Definitions.Trees
import Shared.Complexity.Circuit.Bool
import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.Complexity.PolyTime.Machine.Circuit
import Shared.Cryptography.Sampling

/-!
# Circuits as data

A circuit can be taken apart, put together and run in polynomial time. A map that is computed in polynomial time has a
circuit that is written in polynomial time (Remark 7.5).
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- A prefix of a uniform string is uniform. -/
theorem law_resize {m n : ℕ} (le : n ≤ m) : law (resize m n) = unif (Str n) :=
  (law_congr fun z => funext fun i => (resize_apply z i).trans (dite_eq_left (i.2.trans_le le))).trans
    (law_coordinates (Fin.castLE_injective le))

variable {α : Type} {e : α → Tree}

@[ptime] theorem ptime_resize {m n : α → ℕ} {x : ∀ a, Str (m a)} (hn : PTime e n)
    (hx : PTime e x) : PTime e fun a => resize (m a) (n a) (x a) :=
  have := PTime.of_listed_fin hx.listed
  PTime.congr (f := fun a (i : Fin (n a)) => if h : i.1 < m a then x a ⟨i, h⟩ else 0) (by ptime)
    fun _ => funext (resize_apply _)

section Gates
variable {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)] {s : α → ℕ}
  {C : ∀ a, Gates (ι a) (κ a) (s a)}

private theorem tables : PTime e C ↔ PTime e fun a => ((C a).op, (C a).left, (C a).right, (C a).out) := .rfl

@[ptime] theorem ptime_op (h : PTime e C) : PTime e fun a => (C a).op := (tables.1 h).fst
@[ptime] theorem ptime_leftWire (h : PTime e C) : PTime e fun a => (C a).left := (tables.1 h).snd.fst
@[ptime] theorem ptime_rightWire (h : PTime e C) : PTime e fun a => (C a).right := (tables.1 h).snd.snd.fst
@[ptime] theorem ptime_outWire (h : PTime e C) : PTime e fun a => (C a).out := (tables.1 h).snd.snd.snd

@[ptime] theorem ptime_gates {op : ∀ a, Fin (s a) → F2 → F2 → F2} {left right : ∀ a, Fin (s a) → ι a ⊕ F2 ⊕ Fin (s a)}
    {out : ∀ a, κ a → ι a ⊕ F2 ⊕ Fin (s a)} (h₁ : PTime e op) (h₂ : PTime e left) (h₃ : PTime e right)
    (h₄ : PTime e out) : PTime e fun a => (⟨op a, left a, right a, out a⟩ : Gates (ι a) (κ a) (s a)) :=
  tables.2 (h₁.pair (h₂.pair (h₃.pair h₄)))

/-- The code of a circuit is polynomial in its numbers of inputs, gates and outputs. -/
theorem psize_netlist {C : ∀ a, Netlist (ι a) (κ a)} (hι : Bounded e ι) (hκ : Listed e κ)
    (hs : PTime e fun a => (C a).1) : PSize e C :=
  have tables : PSize e fun a => ((C a).2.op, (C a).2.left, (C a).2.right, (C a).2.out) := Bounded.psize (by ptime) _
  hs.size.pair tables

variable [∀ a, Finite (ι a)]

@[ptime] theorem ptime_gates_run {x : ∀ a, ι a → F2} (h : PTime e C) (hx : PTime e x) :
    PTime e fun a => (C a).run (x a) :=
  PTime.subst (f := fun a x => (C a).run x) (UGates.run ⟨PTime.of_listed_fin (ptime_op h).listed, (ptime_op h).unlam,
    (ptime_leftWire h).unlam, (ptime_rightWire h).unlam, (ptime_outWire h).unlam⟩ (ptime_outWire h).listed) hx

@[ptime] theorem ptime_run {C : ∀ a, Netlist (ι a) (κ a)} {x : ∀ a, ι a → F2} (h : PTime e C) (hx : PTime e x) :
    PTime e fun a => (C a).run (x a) := ptime_gates_run (C := fun a => (C a).2) (PTree.snd h) hx

theorem exists_netlist (f : ∀ a, (ι a → F2) → κ a → F2) (hf : PTime (ext e fun a => ι a → F2) fun p => f p.1 p.2)
    (hι : Listed e ι) (hκ : Listed e κ) : ∃ C : ∀ a, Netlist (ι a) (κ a), PTime e C ∧ ∀ a, (C a).run = f a :=
  let ⟨s, C, ⟨size, op, left, right, out⟩, run⟩ := hf.exists_uGates hι hκ
  have hC : PTime e C := tables.2 <| (PTime.lam (.fin size) op).pair <|
    (PTime.lam (.fin size) left).pair <| (PTime.lam (.fin size) right).pair (.lam hκ out)
  ⟨fun a => ⟨s a, C a⟩, PTree.node size hC, run⟩

end Gates

namespace CircuitObfuscator
variable {l s : α → ℕ} {O : ∀ a, CircuitObfuscator (l a) (s a)}

@[ptime] theorem ptime_coins (h : PTime e O) : PTime e fun a => (O a).coins := PTree.fst h
@[ptime] theorem ptime_length (h : PTime e O) : PTime e fun a => (O a).length := PTree.fst (PTree.snd h)
@[ptime] theorem ptime_obfCircuit (h : PTime e O) : PTime e fun a => (O a).obfCircuit :=
  PTree.fst (PTree.snd (PTree.snd h))
@[ptime] theorem ptime_evalCircuit (h : PTime e O) : PTime e fun a => (O a).evalCircuit :=
  PTree.snd (PTree.snd (PTree.snd h))

@[ptime] theorem ptime_mk {r b : α → ℕ} {C : ∀ a, Netlist (Position (l a) (s a) ⊕ Fin (r a)) (Fin (b a))}
    {D : ∀ a, Netlist (Fin (b a) ⊕ Fin (l a)) (Fin (s a))} (hr : PTime e r) (hb : PTime e b) (hC : PTime e C)
    (hD : PTime e D) : PTime e fun a => CircuitObfuscator.mk (r a) (b a) (C a) (D a) :=
  PTree.node hr (PTree.node hb (PTree.node hC hD))

end CircuitObfuscator

namespace ProgramCircuits
variable {d m : α → ℕ} {P : ∀ a, ProgramCircuits (d a) (m a)}

@[ptime] theorem ptime_stateLength (h : PTime e P) : PTime e fun a => (P a).stateLength := PTree.fst h
@[ptime] theorem ptime_next (h : PTime e P) : PTime e fun a => (P a).next := PTree.fst (PTree.snd h)
@[ptime] theorem ptime_out (h : PTime e P) : PTime e fun a => (P a).out := PTree.snd (PTree.snd h)

@[ptime] theorem ptime_mk {σ : α → ℕ} {C : ∀ a, Netlist (Fin (σ a) ⊕ Unit) (Fin (σ a))}
    {D : ∀ a, Netlist (Fin (σ a)) (Fin (m a))} (hσ : PTime e σ) (hC : PTime e C) (hD : PTime e D) :
    PTime e fun a => ProgramCircuits.mk (d := d a) (σ a) (C a) (D a) := PTree.node hσ (PTree.node hC hD)

end ProgramCircuits

namespace EncodingCircuits
variable {σ d m : α → ℕ} {E : ∀ a, EncodingCircuits (σ a) (d a) (m a)}

@[ptime] theorem ptime_coins (h : PTime e E) : PTime e fun a => (E a).coins := PTree.fst h
@[ptime] theorem ptime_length (h : PTime e E) : PTime e fun a => (E a).length := PTree.fst (PTree.snd h)
@[ptime] theorem ptime_enc (h : PTime e E) : PTime e fun a => (E a).enc := PTree.fst (PTree.snd (PTree.snd h))
@[ptime] theorem ptime_read (h : PTime e E) : PTime e fun a => (E a).read := PTree.snd (PTree.snd (PTree.snd h))

@[ptime] theorem ptime_mk {r b : α → ℕ} {C : ∀ a, Netlist (Fin (σ a) ⊕ Fin (r a)) (Fin (b a))}
    {D : ∀ a, Netlist (Fin (b a) ⊕ Fin (d a)) (Fin (m a))} (hr : PTime e r) (hb : PTime e b) (hC : PTime e C)
    (hD : PTime e D) : PTime e fun a => EncodingCircuits.mk (r a) (b a) (C a) (D a) :=
  PTree.node hr (PTree.node hb (PTree.node hC hD))

end EncodingCircuits
end PathHiding
