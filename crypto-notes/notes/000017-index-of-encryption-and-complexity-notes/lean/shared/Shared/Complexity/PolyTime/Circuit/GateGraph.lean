import Shared.Complexity.Circuit.GateGraph
import Shared.Complexity.PolyTime.Circuit.Gates
import Shared.Complexity.PolyTime.Search.Numbering

/-! From graphs of gates of bounded fan-in computed in polynomial time one obtains computed lists of gates. -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {ι κ G : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (G a)]
  [∀ a, Finite (G a)] {K K' J : Type} [Coded K] [Finite K] [Coded K'] [Finite K'] [Coded J] [Finite J]

/-- The maps `f a` are given by computed lists of gates. -/
def HasUGates (e : α → Tree) (f : ∀ a, (ι a → F2) → κ a → F2) : Prop :=
  ∃ (s : α → ℕ) (C : ∀ a, Gates (ι a) (κ a) (s a)), UGates e C ∧ ∀ a, (C a).run = f a

/-- The nodes are listed, and the operation and arguments of each node and the output wires are computed
in polynomial time. -/
structure UGateGraph (e : α → Tree) (N : ∀ a, GateGraph (ι a) (κ a) (G a) K) : Prop where
  nodes : Listed e G
  op : PTime (ext e G) fun p => (N p.1).op p.2
  arg : PTime (ext e G) fun p => (N p.1).arg p.2
  out : PTime (ext e κ) fun p => (N p.1).out p.2

theorem UGateGraph.expand {N : ∀ a, GateGraph (ι a) (κ a) (G a) K} (h : UGateGraph e N)
    (H : ((K → F2) → F2) → GateGraph K Unit J K') (root : J) : UGateGraph e fun a => (N a).expand H root := by
  obtain ⟨nodes, op, arg, out⟩ := h
  have inner {Y : Type} [Coded Y] (t : ((K → F2) → F2) → J → Y) :
      PTime (ext e fun a => G a × J) fun p => t ((N p.1).op p.2.1) p.2.2 := by ptime
  refine ⟨by ptime, inner fun l => (H l).op, ?_, ?_⟩
  · have := inner fun l => (H l).arg
    simp only [GateGraph.expand, Sum.map, Function.comp_def, id]
    ptime
  · simp only [GateGraph.expand, Sum.map, Function.comp_def, id]
    ptime

theorem UGateGraph.number {N : ∀ a, GateGraph (ι a) (κ a) (G a) Bool} (h : UGateGraph e N) {n : α → ℕ}
    {φ : ∀ a, G a ≃ Fin (n a)} (hφ : PTime e fun a g => φ a g) (hφ' : PTime e fun a i => (φ a).symm i) :
    UGates e fun a => (N a).number (φ a) := by
  obtain ⟨nodes, op, arg, out⟩ := h
  have index := hφ.unlam
  have node := hφ'.unlam
  refine ⟨.of_listed_fin hφ'.listed, ?_, ?_, ?_, ?_⟩ <;>
    simp only [GateGraph.number, Sum.map, Function.comp_def, id] <;> ptime

/-- Each operation is replaced by a fixed circuit, and the gates are numbered in the order given by the rank. -/
theorem UGateGraph.hasUGates {N : ∀ a, GateGraph (ι a) (κ a) (G a) K} (h : UGateGraph e N) {rk : ∀ a, G a → ℕ}
    (hrk : PTime (ext e G) fun p => rk p.1 p.2) {f : ∀ a, (ι a → F2) → κ a → F2}
    (hf : ∀ a, (N a).Computes (rk a) (f a)) : HasUGates e f := by
  obtain ⟨s, C, hC⟩ := Gates.exists_table K
  have := fun a => Fintype.ofFinite (G a × Option (Fin s))
  have small := h.expand (fun l => (C l).graph) none
  obtain ⟨φ, hφ, hφ', mono⟩ := small.nodes.exists_equivFin_rank
    (rk := fun a p => rk a p.1 * (s + 1) + p.2.elim s Fin.val) (by ptime)
  refine ⟨_, _, small.number hφ hφ', fun a => ((hf a).expand (fun l => hC l ▸ (C l).computes_graph) ?_
    fun _ => rfl).run_number (mono a)⟩
  rintro (_ | j)
  exacts [s.lt_succ_self, j.2.trans s.lt_succ_self]

end Complexity
