import AnyHardCode.LargeField.Solver.Tables

/-! # Padding graphs

A circuit for graph isomorphism on `V` vertices also serves for all smaller graphs, since we can add vertices to them. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv

namespace ColoredGraph
variable {v V : ℕ} (le : v ≤ V) {G H : ColoredGraph v}

/-- The new vertices are isolated, and each has a color of its own. -/
def pad (G : ColoredGraph v) : ColoredGraph V where
  graph := G.graph.map (Fin.castLEEmb le)
  color i := if h : i.val < v then (G.color ⟨i, h⟩).castLE le else i

theorem adj_pad {i j : Fin V} :
    (G.pad le).graph.Adj i j ↔ ∃ i' j', G.graph.Adj i' j' ∧ i'.castLE le = i ∧ j'.castLE le = j :=
  SimpleGraph.map_adj ..

/-- What a permutation does to the old vertices, if it keeps them among themselves. -/
def unpad (σ : Perm (Fin V)) : Perm (Fin v) :=
  if h : ∀ i : Fin v, (σ (i.castLE le)).val < v then
    .ofBijective (fun i => ⟨_, h i⟩) (Finite.injective_iff_bijective.1 fun i j => by simp [Fin.val_inj])
  else 1

theorem IsIso.pad {π : Perm (Fin v)} (iso : G.IsIso H π) : ∃ σ, (G.pad le).IsIso (H.pad le) σ := by
  obtain ⟨σ, old, new⟩ : ∃ σ : Perm (Fin V), (∀ i : Fin v, σ (i.castLE le) = (π i).castLE le) ∧
      ∀ i ∉ Set.range (Fin.castLE le), σ i = i :=
    ⟨π.viaEmbedding (Fin.castLEEmb le), π.viaEmbedding_apply _, π.viaEmbedding_apply_of_notMem (Fin.castLEEmb le)⟩
  have back (i : Fin v) (j) : (π i).castLE le = σ j ↔ i.castLE le = j := by rw [← old, σ.apply_eq_iff_eq]
  refine ⟨σ, ?_, funext fun i => ?_⟩
  · ext i j
    rw [SimpleGraph.comap_adj, adj_pad, adj_pad, π.surjective.exists₂]
    simp only [back, ← iso.1, SimpleGraph.comap_adj]
  · by_cases h : i ∈ Set.range (Fin.castLE le)
    · obtain ⟨i, rfl⟩ := h
      simp [ColoredGraph.pad, old, ← iso.2]
    · simp [ColoredGraph.pad, new i h, show ¬i.val < v by simpa using h]

theorem IsIso.unpad {σ : Perm (Fin V)} (iso : (G.pad le).IsIso (H.pad le) σ) : G.IsIso H (unpad le σ) := by
  have color (i : Fin v) := congrFun iso.2 (i.castLE le)
  have old (i : Fin v) : (σ (i.castLE le)).val < v := by
    by_contra new
    have same : σ (i.castLE le) = (G.color i).castLE le := by simpa [ColoredGraph.pad, new] using color i
    exact new (same ▸ (G.color i).isLt)
  have moves : σ ∘ Fin.castLEEmb le = Fin.castLEEmb le ∘ ColoredGraph.unpad le σ := by
    rw [ColoredGraph.unpad, dite_eq_left old]
    rfl
  refine ⟨?_, funext fun i => ?_⟩
  · rw [← SimpleGraph.comap_map_eq (Fin.castLEEmb le) H.graph, SimpleGraph.comap_comap, ← moves]
    exact congr(SimpleGraph.comap (Fin.castLEEmb le) $(iso.1)).trans (SimpleGraph.comap_map_eq ..)
  · simpa [ColoredGraph.pad, ColoredGraph.unpad, old] using color i

end ColoredGraph

/-- The procedure that first pads the graphs to `V` vertices, unless they have more. -/
def IsoFinder.padded (iso : IsoFinder) (V : ℕ) : IsoFinder where
  find {v} G H := if le : v ≤ V then ColoredGraph.unpad le (iso.find (G.pad le) (H.pad le)) else iso.find G H
  correct G H := fun ⟨π, same⟩ => by
    split_ifs with le
    exacts [(iso.correct _ _ (same.pad le)).unpad le, iso.correct G H ⟨π, same⟩]

/-! ## Polynomial time -/

namespace ColoredGraph
variable {α : Type} {e : α → Tree} {v V : α → ℕ} {le : ∀ a, v a ≤ V a} {G : ∀ a, ColoredGraph (v a)}

@[ptime] theorem ptime_pad (hV : PTime e V) (hG : PTime e G) : PTime e fun a => (G a).pad (le a) := by
  have := ptime_vertices hG
  exact ptime_of_parts (by simp only [pad]; ptime) (by simp only [adj_pad]; ptime)

@[ptime] theorem ptime_unpad {σ : ∀ a, Perm (Fin (V a))} (hv : PTime e v) (hσ : PTime e σ) :
    PTime e fun a => unpad (le a) (σ a) := by
  unfold unpad
  ptime
  exact .equiv (by simp only [ofBijective_apply]; ptime)

end ColoredGraph
end AnyHardCode
