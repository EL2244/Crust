import ThreeXors.Background.Circuits.PlacementOnUniversalTopology
import Foundations.PolyTime.Circuit.Gates
import Foundations.PolyTime.Search.Numbering

/-! # Writing a description in polynomial time

Lemma 12.11(b) with the running time of Remark 12.52. Each bit of the description of a circuit with hidden inputs is a
constant or a hidden input, and which one it is can be computed in polynomial time from the list of gates
(`UGates.exists_description`). -/

open scoped Classical

noncomputable section

namespace Pke

open Unif Kdm

universe u

variable {α : Type u} {e : α → Unif.Tree} {N l m t s m' : α → ℕ}

theorem ptime_opSources {φ : α → F2 → F2 → F2} {u v : α → F2 ⊕ ℕ} {j : α → ℕ} {a b : α → F2} (hφ : PTime e φ)
    (hu : PTime e u) (hv : PTime e v) (hj : PTime e j) (ha : PTime e a) (hb : PTime e b) :
    PTime e fun p => opSources (φ p) (u p) (v p) (j p) (a p) (b p) := by
  unfold opSources opGates
  ptime

theorem ptime_source {k : α → ℕ} {v : ∀ a, (Fin (N a) ⊕ Fin (l a)) ⊕ F2 ⊕ Fin (t a)} (hN : PTime e N) (hl : PTime e l)
    (hk : PTime e k) (hv : PTime e v) : PTime e fun a => source (k a) (v a) := by
  unfold source
  ptime

/-- The gate and the entry of its truth table that a position of a description stands for are computable. -/
theorem ptime_rowEquiv_symm {W : α → ℕ} (hW : PTime e W) : PTime e fun a r => (rowEquiv (W a)).symm r := by
  refine .equiv_symm (by ptime) (.lam (by ptime) ?_)
  change PTime _ fun p : Σ a, Row (W a) => Notions.row (W p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  unfold Notions.row
  ptime

/-- For a circuit that can be written in polynomial time, one can compute the projection π from its hidden inputs to a
description. That description computes the circuit's outputs from the public inputs, resized to m' bits. -/
theorem Unif.UGates.exists_description {C : ∀ a, Gates (Fin (N a) ⊕ Fin (l a)) (Fin (m a)) (t a)}
    (h : UGates e C) (hN : PTime e N) (hl : PTime e l) (hm : PTime e m) (hs : PTime e s) (hm' : PTime e m') :
    ∃ π : ∀ a, Fin (4 * (l a + s a + m' a) ^ 2) → F2 ⊕ Fin (N a), PTime e π ∧
      ∀ a, 1 ≤ l a → N a + t a ≤ s a → ∀ x y,
        Notions.Description.run (n := l a) (s := s a) (m := m' a) (fun r => (π a r).elim id x) y =
          resize (m a) (m' a) ((C a).run (Sum.elim x y)) := by
  refine ⟨fun a q => let r := (rowEquiv _).symm q; (C a).entry (s a) r.1 r.2.1 r.2.2.1 r.2.2.2, ?_,
    fun a hl hs x y => funext fun o => (run_tables (fun i j b c => ((C a).entry (s a) i j b c).elim id x) y o).trans
      ((C a).wire_out x y hl hs o)⟩
  have rows := (ptime_rowEquiv_symm (W := fun a => l a + s a + m' a) (by ptime)).unlam
  cases h
  unfold Gates.entry
  ptime [ptime_opSources, ptime_source]

end Pke
