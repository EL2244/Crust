import CircularFlows.Graphs.Orientations
import CircularFlows.Sharpness.Complete

/-! # Parallel edges are not needed

Replace each vertex by a large complete graph, and attach the old edges at distinct vertices. The result is simple. A cut that
splits one of the complete graphs is large, and any other cut is a cut of the old graph. Contracting the complete graphs takes
a modulo orientation back to the old graph. -/

namespace CircularFlows
open CircularFlows Finset

namespace Multigraph
variable {V E : Type} (G : Multigraph V E) {n l m : ℕ}

/-- Each vertex is replaced by a complete graph on `n` vertices, and the edge `e` is attached at the vertices numbered
`place e`. -/
def withCliques (place : E → Fin n) : Multigraph (V × Fin n) (E ⊕ V × {p : Fin n × Fin n // p.1 < p.2}) where
  tail := Sum.elim (fun e => (G.tail e, place e)) fun p => (p.1, (completeGraph n).tail p.2)
  head := Sum.elim (fun e => (G.head e, place e)) fun p => (p.1, (completeGraph n).head p.2)

variable {G} {place : E → Fin n}

theorem withCliques_isSimple (loopless : G.IsLoopless) (injective : place.Injective) : (G.withCliques place).IsSimple := by
  constructor
  · rintro (e | ⟨v, p⟩) same
    exacts [loopless e (congrArg Prod.fst same), p.2.ne (congrArg Prod.snd same)]
  · have across (e v) : s(G.tail e, G.head e) ≠ s(v, v) := fun same => loopless e (by grind)
    rintro (e | ⟨v, p⟩) (e' | ⟨v', p'⟩) same
    · have : s(place e, place e) = s(place e', place e') := congrArg (Sym2.map Prod.snd) same
      exact congrArg _ (injective (by simpa using this))
    · exact absurd (congrArg (Sym2.map Prod.fst) same) (across e v')
    · exact absurd (congrArg (Sym2.map Prod.fst) same).symm (across e' v)
    · have : s(v, v) = s(v', v') := congrArg (Sym2.map Prod.fst) same
      obtain rfl : v = v' := by simpa using this
      obtain rfl : p = p' := Complete.isSimple.2 (congrArg (Sym2.map Prod.snd) same)
      rfl

variable [Fintype V] [Fintype E]

theorem IsEdgeConnected.withCliques (connected : G.IsEdgeConnected l) (large : l < n) (place : E → Fin n) :
    (G.withCliques place).IsEdgeConnected l := by
  classical
  rintro S ⟨u, i⟩ hu ⟨v, j⟩ hv
  by_cases! split : ∃ w a b, (w, a) ∈ S ∧ (w, b) ∉ S
  · obtain ⟨w, a, b, ha, hb⟩ := split
    refine le_trans (by omega) ((Complete.isEdgeConnected {c | (w, c) ∈ S} a (by simpa) b (by simpa)).trans ?_)
    exact card_le_card_of_injOn (fun p => .inr (w, p)) (fun p hp => by simpa [Multigraph.withCliques] using hp)
      fun _ _ _ _ same => by simpa using same
  · refine (connected {w | (w, i) ∈ S} u (by simpa) v (by simpa using fun h => hv (split v i j h))).trans ?_
    have whole (w a) : (w, a) ∈ S ↔ (w, i) ∈ S := ⟨split w a i, split w i a⟩
    exact card_le_card_of_injOn .inl (fun e he => by simpa [Multigraph.withCliques, whole] using he)
      Sum.inl_injective.injOn

theorem HasModuloOrientation.of_withCliques (h : (G.withCliques place).HasModuloOrientation m) :
    G.HasModuloOrientation m := by
  classical
  rw [hasModuloOrientation_iff] at h ⊢
  obtain ⟨σ, unit, dvd⟩ := h
  refine ⟨fun e => σ (.inl e), fun _ => unit _, fun v => ?_⟩
  have : G.boundary (fun e => σ (.inl e)) v = ((G.withCliques place).identify Prod.fst).boundary σ v := by
    rw [boundary_eq, boundary_eq, Fintype.sum_sum_type]
    exact (add_eq_left.2 (sum_eq_zero fun _ _ => sub_self _)).symm
  rw [this, boundary_identify]
  exact dvd_sum fun w _ => dvd w

end Multigraph

/-- **An edge-connectivity that forces a modulo orientation in simple graphs forces one in all loopless graphs.** -/
theorem forcesOrientation_of_simple {l m : ℕ} (forces : ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
    G.IsSimple → G.IsEdgeConnected l → G.HasModuloOrientation m) : ForcesOrientation l m := by
  intro V E _ _ G loopless connected
  obtain ⟨place⟩ : Nonempty (E ↪ Fin (Fintype.card E + l + 1)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  exact (forces _ _ _ (Multigraph.withCliques_isSimple loopless place.injective)
    (connected.withCliques (by omega) place)).of_withCliques

end CircularFlows
