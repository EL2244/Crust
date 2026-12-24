import Shared.Complexity.Circuit.Bool
import Shared.Complexity.PolyTime.Machine.Circuit
import Shared.Complexity.PolyTime.Circuit.GateAdvice
import Shared.Complexity.PolyTime.Bridge

/-!
# Polynomial time and circuits

A circuit can be evaluated in polynomial time. Conversely, a map that takes polynomial time has circuits of polynomial size,
and these can be written down in polynomial time.
-/

noncomputable section

namespace Complexity

universe u

section Calculus
variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
  {s : α → ℕ} {C : ∀ a, Gates (ι a) (κ a) (s a)}

@[ptime] theorem PTime.f2OfBool {b : α → Bool} (h : PTime e b) : PTime e fun a => F2.ofBool (b a) :=
  .app (fun _ => F2.ofBool) b (.const _) h
@[ptime] theorem PTime.f2ToBool {c : α → F2} (h : PTime e c) : PTime e fun a => F2.toBool (c a) :=
  .app (fun _ => F2.toBool) c (.const _) h

@[ptime] theorem PTime.gatesOp (h : PTime e C) : PTime e fun a => (C a).op := PTree.fst h
@[ptime] theorem PTime.gatesLeft (h : PTime e C) : PTime e fun a => (C a).left := (PTree.snd h).fst
@[ptime] theorem PTime.gatesRight (h : PTime e C) : PTime e fun a => (C a).right := (PTree.snd h).snd.fst
@[ptime] theorem PTime.gatesOut (h : PTime e C) : PTime e fun a => (C a).out := (PTree.snd h).snd.snd

@[ptime] theorem PTime.gatesMk {op : ∀ a, Fin (s a) → F2 → F2 → F2} {l r : ∀ a, Fin (s a) → ι a ⊕ F2 ⊕ Fin (s a)}
    {out : ∀ a, κ a → ι a ⊕ F2 ⊕ Fin (s a)} (hop : PTime e op) (hl : PTime e l) (hr : PTime e r) (hout : PTime e out) :
    PTime e fun a => Gates.mk (op a) (l a) (r a) (out a) := PTree.node hop (PTree.node hl (PTree.node hr hout))

@[ptime] theorem Bounded.gates (hι : Bounded e ι) (hκ : Listed e κ) (hs : PTime e s) :
    Bounded e fun a => Gates (ι a) (κ a) (s a) :=
  have wires : Bounded e fun a => ι a ⊕ F2 ⊕ Fin (s a) := hι.sum ((Bounded.const F2).sum (Listed.fin hs).bounded)
  have args : Bounded e fun a => Fin (s a) → ι a ⊕ F2 ⊕ Fin (s a) := .pi (.fin hs) (wires.pull _ Complexity.ptree_ext)
  have outs : Bounded e fun a => κ a → ι a ⊕ F2 ⊕ Fin (s a) := .pi hκ (wires.pull _ Complexity.ptree_ext)
  have ops : Bounded e fun a => Fin (s a) → F2 → F2 → F2 := .pi (.fin hs) (.const _)
  (ops.prod (args.prod (args.prod outs))).of_codes (fun _ C => (C.op, C.left, C.right, C.out)) fun _ _ => rfl

theorem UGates.ptime (h : UGates e C) (hκ : Listed e κ) : PTime e C :=
  .gatesMk (.lam (.fin h.size) h.op) (.lam (.fin h.size) h.left) (.lam (.fin h.size) h.right) (.lam hκ h.out)

theorem PTime.uGates (h : PTime e C) : UGates e C :=
  ⟨.of_listed_fin h.gatesOp.listed, h.gatesOp.unlam, h.gatesLeft.unlam, h.gatesRight.unlam, h.gatesOut.unlam⟩

variable [∀ a, Finite (ι a)]

/-- Evaluating a list of gates. -/
@[ptime] theorem PTime.gatesRun {x : ∀ a, ι a → F2} (h : PTime e C) (hx : PTime e x) : PTime e fun a => (C a).run (x a) :=
  PTime.subst (f := fun a x => (C a).run x) (h.uGates.run h.gatesOut.listed) hx

/-- Evaluating a circuit. -/
@[ptime] theorem PTime.netlistRun {N : ∀ a, Netlist (ι a) (κ a)} {x : ∀ a, ι a → F2} (h : PTime e N) (hx : PTime e x) :
    PTime e fun a => (N a).run (x a) := PTime.gatesRun (C := fun a => (N a).2) h.sigmaSnd hx

/-- The circuits of a polynomial-time map on tuples of bits can be written down in polynomial time. Whatever the map depends on
beside its argument, such as a key, is built into the circuit. -/
theorem PTime.exists_netlist {f : ∀ a, (ι a → F2) → κ a → F2} (hf : PTime (ext e fun a => ι a → F2) fun p => f p.1 p.2)
    (hι : Listed e ι := by ptime) (hκ : Listed e κ := by ptime) :
    ∃ N : ∀ a, Netlist (ι a) (κ a), PTime e N ∧ ∀ a, (N a).run = f a :=
  let ⟨s, C, hC, run⟩ := hf.exists_uGates hι hκ
  ⟨fun a => ⟨s a, C a⟩, .sigmaMk hC.size (hC.ptime hκ), run⟩

variable {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]

/-- The same for a map between any types made of bits. -/
theorem PTime.exists_netlist_bits {f : ∀ a, X a → Y a} (hf : PTime (ext e X) fun p => f p.1 p.2)
    (hX : PSpace e X := by ptime) (hY : PSpace e Y := by ptime) : ∃ N : ∀ a, Netlist (Idx (X a)) (Idx (Y a)),
      PTime e N ∧ ∀ a x, (N a).run (Complexity.bits x) = Complexity.bits (f a x) := by
  have base : PTree (fun p : Σ a, X a => .node (e p.1) (enc (Complexity.bits p.2))) fun p => e p.1 := PTree.self.fst
  obtain ⟨s, C, hC, run⟩ := exists_uGates_on (val := fun _ => Complexity.bits) (f := fun a x => Complexity.bits (f a x))
    (.bits (hY.read.pull _ base) (hY.idx.pull _ base) (hf.pull (fun p => p) (base.node hX.write))) hX.idx hY.idx
  exact ⟨fun a => ⟨s a, C a⟩, .sigmaMk hC.size (hC.ptime hY.idx), run⟩

/-- A test that takes polynomial time has circuits of polynomial size. -/
theorem PDec.hasCirc {p : ∀ a, X a → Prop} [∀ a x, Decidable (p a x)] (h : PDec (ext e X) fun q => p q.1 q.2)
    (hX : PSpace e X := by ptime) : ∃ s, PBound e s ∧ ∀ a, HasCirc (fun x => decide (p a x)) (s a) :=
  PTime.hasCirc (Y := fun _ => Bool) (f := fun a x => decide (p a x)) (.decide h) hX (.const Bool)

end Calculus

/-- **The circuit value problem** is solvable in polynomial time. -/
theorem polyTime_netlistRun : PolyTime fun p : Σ n m, Netlist (Fin n) (Fin m) × (Fin n → F2) => p.2.2.1.run p.2.2.2 :=
  PTime.polyTime (by ptime)

/-- **Polynomial time gives circuits of polynomial size.** -/
theorem PolyTime.hasCirc {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))]
    [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] {f : ∀ n, X n → Y n}
    (h : PolyTime fun p : Σ n, X n => f p.1 p.2) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ c, ∀ n, HasCirc (f n) (poly c n) := by
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := enc) (f := f) h.ptime hX hY
  obtain ⟨c, -, hc⟩ := hs.exists_le_poly (t := fun n => n) 0
  exact ⟨c, fun n => (circ n).mono (hc n)⟩

/-- **Polynomial time gives uniform circuits.** -/
theorem PolyTime.exists_netlist {α : Type} [Coded α] {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
    [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] {f : ∀ a, (ι a → F2) → κ a → F2} (h : PolyTime fun p : Σ a, ι a → F2 => f p.1 p.2)
    (hι : Listed enc ι := by ptime) (hκ : Listed enc κ := by ptime) :
    ∃ N : ∀ a, Netlist (ι a) (κ a), PolyTime N ∧ ∀ a, (N a).run = f a :=
  let ⟨N, hN, run⟩ := PTime.exists_netlist (e := enc) (f := f) h.ptime hι hκ
  ⟨N, hN.polyTime, run⟩

end Complexity
