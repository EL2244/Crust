import AnyHardCode.Definitions
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Spaces

/-! # Colored graphs in polynomial time

Machines and circuits read a graph, or an isomorphism of two graphs, through its tables. -/

noncomputable section
namespace AnyHardCode.ColoredGraph
open Complexity Cryptography Equiv

variable {α : Type} {e : α → Tree} {v : α → ℕ} {G : ∀ a, ColoredGraph (v a)}

@[ptime] theorem ptime_color (hG : PTime e G) : PTime e fun a => (G a).color := PTree.snd hG

theorem ptime_vertices (hG : PTime e G) : PTime e v := .of_listed_fin (ptime_color hG).listed

@[ptime] theorem pdec_adj {i j : ∀ a, Fin (v a)} (hG : PTime e G) (hi : PTime e i) (hj : PTime e j) :
    PDec e fun a => (G a).graph.Adj (i a) (j a) :=
  have matrix : PTime e fun a => (G a).tables.1 := PTree.fst hG
  (PDec.eq (.app _ _ (.app _ _ matrix.rows hi) hj) (.const (1 : F2))).congr fun a => by simp [tables]

open Classical in
theorem ptime_of_parts (color : PTime e fun a => (G a).color)
    (adj : PDec (ext (ext e fun a => Fin (v a)) fun p => Fin (v p.1)) fun p => (G p.1.1).graph.Adj p.1.2 p.2) : PTime e G :=
  have matrix : PTime e fun a i j => if (G a).graph.Adj i j then (1 : F2) else 0 :=
    .lam color.listed (.lam (color.listed.pull _ ptree_ext) (.ite adj (.const 1) (.const 0)))
  PTree.node matrix color

instance {v : ℕ} : Coded (Idx (ColoredGraph v)) := inferInstanceAs (Coded (Idx (Mat F2 v × (Fin v → Fin v))))

instance {v : ℕ} : Coded (Idx (Perm (Fin v))) := inferInstanceAs (Coded (Idx (Fin v → Fin v)))

theorem pspace (hv : PTime e v) : PSpace e fun a => ColoredGraph (v a) :=
  have h : PSpace e fun a => Mat F2 (v a) × (Fin (v a) → Fin (v a)) := by ptime
  ⟨h.idx, PTime.pull h.read (fun p : Σ a, ColoredGraph (v a) × Idx (ColoredGraph (v a)) => ⟨p.1, p.2.1.tables, p.2.2⟩) .self,
    PTime.pull h.write (fun p : Σ a, ColoredGraph (v a) => ⟨p.1, p.2.tables⟩) .self⟩

theorem pspace_perm (hv : PTime e v) : PSpace e fun a => Perm (Fin (v a)) :=
  have h : PSpace e fun a => Fin (v a) → Fin (v a) := by ptime
  ⟨h.idx, PTime.pull h.read (fun p : Σ a, Perm (Fin (v a)) × Idx (Perm (Fin (v a))) => ⟨p.1, p.2.1, p.2.2⟩) .self,
    PTime.pull h.write (fun p : Σ a, Perm (Fin (v a)) => ⟨p.1, p.2⟩) .self⟩

end AnyHardCode.ColoredGraph
