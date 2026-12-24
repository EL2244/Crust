import Nechiporuk.Basic.Networks

/-!
# From a network to a span program (Lemma 6.5)

There is a basis vector for each node and for each edge. The available vectors are the equations of the recurrence that
counts the consistent paths to the sink.
-/

noncomputable section

namespace Nechiporuk.Network

open Finset Submodule Classical

variable {ι : Type} (K : Type) [Field K] (G : Network ι)

private def basis (c : G.Node ⊕ G.Edge) : G.Node ⊕ G.Edge → K := Pi.single c 1

/-- A node other than the sink is the sum of the edges that leave it. An edge is its head if it is consistent, and zero if
it is not. The target says that the source is the sink. -/
private abbrev spanProgram : SpanProgram K ι where
  Coordinate := G.Node ⊕ G.Edge
  Row := {v // v ≠ G.sink} ⊕ G.Edge ⊕ {e // G.label e ≠ none}
  target := basis K G (.inl G.source) - basis K G (.inl G.sink)
  vector
    | .inl v => basis K G (.inl v) - ∑ e with G.tail e = v, basis K G (.inr e)
    | .inr (.inl e) => basis K G (.inr e) - basis K G (.inl (G.head e))
    | .inr (.inr e) => basis K G (.inr e)
  label
    | .inl _ => none
    | .inr (.inl e) => G.label e
    | .inr (.inr e) => (G.label e).map fun l => (l.1, !l.2)

private theorem size_spanProgram : (spanProgram K G).size = 2 * G.size := by
  have labelled (e : {e // G.label e ≠ none}) := e.2
  simp only [SpanProgram.size, ncard_setOf, card_filter, Fintype.sum_sum_type]
  simp [labelled, size, ncard_setOf, two_mul, sum_ite, Fintype.card_subtype]

private theorem consistent_negation (x : ι → Bool) {l : Label ι} (h : l ≠ none) :
    Consistent x (l.map fun l => (l.1, !l.2)) ↔ ¬ Consistent x l := by
  cases l <;> simp_all [Bool.eq_not]

variable {G} {x : ι → Bool}

/-- The span program accepts exactly if the number of accepting paths is 1 in the field. -/
private theorem spanProgram_accepts (acyclic : (G.subgraph x).Acyclic) :
    (spanProgram K G).Accepts x ↔ (G.pathCount x : K) = 1 := by
  obtain ⟨ω, source, sink, recurrence⟩ : ∃ ω : G.Node → K, G.pathCount x = ω G.source ∧ ω G.sink = 1 ∧
      ∀ v ≠ G.sink, ω v = ∑ e with G.tail e = v, if Consistent x (G.label e) then ω (G.head e) else 0 := by
    refine ⟨fun v => (G.subgraph x).walkSum (fun _ => 1) v G.sink, pathCount_eq_walkSum acyclic,
      acyclic.walkSum_self _ _, fun v hv => (acyclic.walkSum_eq _ v G.sink).trans ?_⟩
    rw [ite_eq_right hv, zero_add, sum_filter]
    refine (sum_subgraph fun e =>
      if G.tail e = v then 1 * (G.subgraph x).walkSum (fun _ => (1 : K)) (G.head e) G.sink else 0).trans ?_
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [source]
  constructor
  · -- The numbers of paths define a linear form that vanishes on the available vectors.
    let z : G.Node ⊕ G.Edge → K := Sum.elim ω fun e => if Consistent x (G.label e) then ω (G.head e) else 0
    obtain ⟨φ, hφ⟩ : ∃ φ : (G.Node ⊕ G.Edge → K) →ₗ[K] K, ∀ c, φ (basis K G c) = z c :=
      ⟨∑ c, z c • LinearMap.proj c, by simp [basis, Pi.single_apply, -Fintype.sum_sum_type, -Sum.forall]⟩
    intro accepts
    have zero : (spanProgram K G).target ∈ LinearMap.ker φ := by
      refine span_le.2 ?_ accepts
      rintro _ ⟨v | e | e, available, rfl⟩
      · simp [hφ, z, ← recurrence v v.2]
      · simp [hφ, z, show Consistent x (G.label e) from available]
      · simp [hφ, z, (consistent_negation x e.2).1 available]
    simpa [hφ, z, sink, sub_eq_zero] using zero
  · -- Modulo the available vectors, each node is its number of paths times the sink.
    intro one
    set U := span K ((spanProgram K G).vector '' {r | Consistent x ((spanProgram K G).label r)})
    have available (r) (h : Consistent x ((spanProgram K G).label r)) : (spanProgram K G).vector r ∈ U :=
      subset_span ⟨r, h, rfl⟩
    suffices ∀ v : G.Node, basis K G (.inl v) - ω v • basis K G (.inl G.sink) ∈ U by
      have target := this G.source
      rwa [one, one_smul] at target
    refine acyclic.induction fun (v : G.Node) ih => ?_
    by_cases hv : v = G.sink
    · simp [hv, sink]
    have edge (e) (he : e ∈ ({e | G.tail e = v} : Finset _)) :
        basis K G (.inr e) - (if Consistent x (G.label e) then ω (G.head e) else 0) • basis K G (.inl G.sink) ∈ U := by
      split_ifs with h
      · simpa using add_mem (available (.inr (.inl e)) h) (ih ⟨e, h⟩ (mem_filter.1 he).2)
      · have labelled : G.label e ≠ none := fun eq => h (eq ▸ trivial)
        simpa using available (.inr (.inr ⟨e, labelled⟩)) ((consistent_negation x labelled).2 h)
    rw [recurrence v hv, sum_smul]
    simpa only [sum_sub_distrib, sub_add_sub_cancel] using add_mem (available (.inl ⟨v, hv⟩) trivial) (sum_mem edge)

/-- **Lemma 6.5.** A network that has no cycle at any input, and exactly `f x` accepting paths, gives a span program for
`f` of twice the size, over every field. -/
theorem exists_spanProgram {f : BooleanFunction ι} (acyclic : ∀ x, (G.subgraph x).Acyclic)
    (count : ∀ x, G.pathCount x = if f x then 1 else 0) :
    ∃ P : SpanProgram K ι, (∀ x, P.Accepts x ↔ f x) ∧ P.size ≤ 2 * G.size :=
  ⟨spanProgram K G, fun x => by simp [spanProgram_accepts K (acyclic x), count], (size_spanProgram K G).le⟩

end Nechiporuk.Network
