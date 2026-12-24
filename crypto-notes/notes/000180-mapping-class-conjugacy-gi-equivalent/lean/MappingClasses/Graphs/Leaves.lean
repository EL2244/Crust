import MappingClasses.Definitions
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# From coloured graphs to plain graphs

Isomorphism of coloured graphs reduces to isomorphism of plain ones. A vertex of colour `c` is given `c + 2` new
neighbours of degree one, its leaves. The old vertices can then be told from the leaves, and their colours are found by
counting.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- An injection that takes one copy of a finite set into another permutes that set. -/
theorem exists_perm_of_forall_exists {V A B : Type*} [Finite V] {i : V → A} {j : V → B} {φ : A → B} (hi : i.Injective)
    (hφ : φ.Injective) (h : ∀ v, ∃ w, φ (i v) = j w) : ∃ ψ : Perm V, ∀ v, φ (i v) = j (ψ v) := by
  choose ψ eq using h
  have injective : ψ.Injective := fun v w e => hi (hφ (by rw [eq, eq, e]))
  exact ⟨.ofBijective ψ injective.bijective_of_finite, eq⟩

section
variable {V : Type} {G H : SimpleGraph V} {c d : V → ℕ}

/-- The graph `G` with `c v + 2` new leaves at each vertex `v`. -/
def withLeaves (G : SimpleGraph V) (c : V → ℕ) : SimpleGraph (V ⊕ Σ v, Fin (c v + 2)) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl v, .inr l => l.1 = v
    | .inr l, .inl v => l.1 = v
    | .inr _, .inr _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h; exacts [G.adj_symm h, h, h, h]⟩
  loopless := ⟨by rintro (v | _) h; exacts [G.irrefl h, h]⟩

/-- An isomorphism keeps the old vertices, since only they have two neighbours. -/
theorem withLeaves.exists_vertex (φ : withLeaves G c ≃g withLeaves H d) (v : V) : ∃ w, φ (.inl v) = .inl w := by
  rcases e : φ (.inl v) with w | l
  · exact ⟨w, rfl⟩
  have leaf (i : Fin (c v + 2)) : φ (.inr ⟨v, i⟩) = .inl l.1 := by
    have adj : (withLeaves H d).Adj (φ (.inl v)) (φ (.inr ⟨v, i⟩)) := φ.map_rel_iff.2 rfl
    rw [e] at adj
    generalize φ (.inr ⟨v, i⟩) = u at adj
    obtain w | _ := u
    exacts [congrArg _ (Eq.symm adj), False.elim adj]
  simpa using φ.injective ((leaf ⟨0, by omega⟩).trans (leaf ⟨1, by omega⟩).symm)

/-- So it takes the leaves of a vertex to leaves of its image. -/
theorem withLeaves.colour_le (φ : withLeaves G c ≃g withLeaves H d) {v w : V} (e : φ (.inl v) = .inl w) :
    c v ≤ d w := by
  have leaf (i : Fin (c v + 2)) : ∃ j, φ (.inr ⟨v, i⟩) = .inr ⟨w, j⟩ := by
    have adj : (withLeaves H d).Adj (φ (.inl v)) (φ (.inr ⟨v, i⟩)) := φ.map_rel_iff.2 rfl
    rcases e' : φ (.inr ⟨v, i⟩) with u | ⟨u, j⟩
    · simpa [← e'] using withLeaves.exists_vertex φ.symm u
    · rw [e, e'] at adj
      obtain rfl : u = w := adj
      exact ⟨j, rfl⟩
  choose f hf using leaf
  simpa using Fintype.card_le_of_injective f fun i j same => by
    simpa using φ.injective (a₁ := .inr ⟨v, i⟩) (a₂ := .inr ⟨v, j⟩) (by rw [hf, hf, same])

/-- The graphs with leaves are isomorphic if and only if the coloured graphs are. -/
theorem withLeaves.nonempty_iso_iff [Finite V] :
    Nonempty (withLeaves G c ≃g withLeaves H d) ↔ ∃ ψ : G ≃g H, ∀ v, d (ψ v) = c v := by
  refine ⟨fun ⟨φ⟩ => ?_, fun ⟨ψ, colour⟩ => ⟨?_⟩⟩
  · obtain ⟨ψ, eq⟩ := exists_perm_of_forall_exists Sum.inl_injective φ.injective (withLeaves.exists_vertex φ)
    refine ⟨⟨ψ, fun {v w} => ?_⟩, fun v => le_antisymm (colour_le φ.symm (by simp [← eq])) (colour_le φ (eq v))⟩
    have := φ.map_rel_iff (a := .inl v) (b := .inl w)
    rwa [eq, eq] at this
  · refine ⟨.sumCongr ψ.toEquiv (.sigmaCongr ψ.toEquiv fun v => finCongr (congrArg (· + 2) (colour v).symm)), ?_⟩
    rintro (_ | _) (_ | _)
    exacts [ψ.map_rel_iff, ψ.eq_iff_eq, ψ.eq_iff_eq, .rfl]

end

variable {A : Type} {e : A → Tree} {V C : A → Type} [∀ a, Coded (V a)] [∀ a, Finite (V a)] [∀ a, Coded (C a)]
  [∀ a, Finite (C a)] {G : ∀ a, SimpleGraph (V a)}

/-- If one can list the vertices of a graph and test for edges, then one can write down an adjacency matrix. -/
theorem exists_ptime_graphCode (hV : Listed e V)
    (adj : PDec (ext e fun a => V a × V a) fun p => (G p.1).Adj p.2.1 p.2.2) :
    ∃ X : A → GraphCode, PTime e X ∧ ∀ a, Nonempty ((X a).graph ≃g G a) := by
  classical
  have (a : A) := Fintype.ofFinite (V a)
  obtain ⟨φ, -, number⟩ := hV.exists_equivFin
  obtain ⟨table, fast, eq⟩ : ∃ table : ∀ a, V a × V a → Bool, PTime e table ∧ ∀ a v w, table a (v, w) ↔ (G a).Adj v w :=
    ⟨fun a p => (G a).Adj p.1 p.2, .lam (hV.prod hV) adj, by simp⟩
  refine ⟨fun a => ⟨Fintype.card (V a), fun i j => table a ((φ a).symm i, (φ a).symm j)⟩, by polytime,
    fun a => ⟨(φ a).symm, fun {i j} => ?_⟩⟩
  simp only [GraphCode.graph, SimpleGraph.fromRel_adj, eq]
  exact ⟨fun h => ⟨ne_of_apply_ne _ h.ne, .inl h⟩, fun h => h.2.elim id .symm⟩

/-- The question whether an automorphism takes one colouring of a graph to another reduces to graph isomorphism. -/
theorem exists_graphs_of_colours {c d : ∀ a, V a → C a} (hV : Listed e V) (hC : Listed e C)
    (adj : PDec (ext e fun a => V a × V a) fun p => (G p.1).Adj p.2.1 p.2.2) (hc : PTime e c) (hd : PTime e d) :
    ∃ X : A → GraphCode × GraphCode, PTime e X ∧
      ∀ a, Isomorphic (X a).1 (X a).2 ↔ ∃ ψ : G a ≃g G a, ∀ v, d a (ψ v) = c a v := by
  classical
  have (a : A) := Fintype.ofFinite (C a)
  obtain ⟨number, fast, -⟩ := hC.exists_equivFin
  have table : PTime e fun a (v w : V a) => decide ((G a).Adj v w) := by polytime
  have code {c : ∀ a, V a → C a} (hc : PTime e c) :=
    exists_ptime_graphCode (e := e) (G := fun a => withLeaves (G a) fun v => number a (c a v)) (by polytime)
      (by dsimp only [withLeaves]; polytime)
  obtain ⟨X, hX, left⟩ := code hc
  obtain ⟨Y, hY, right⟩ := code hd
  refine ⟨fun a => (X a, Y a), by polytime, fun a => ?_⟩
  obtain ⟨⟨left⟩, ⟨right⟩⟩ := And.intro (left a) (right a)
  have := withLeaves.nonempty_iso_iff (G := G a) (H := G a) (c := fun v => number a (c a v))
    (d := fun v => number a (d a v))
  simp only [Fin.val_inj, (number a).apply_eq_iff_eq] at this
  rw [← this]
  exact ⟨fun ⟨φ⟩ => ⟨left.symm.trans (φ.trans right)⟩, fun ⟨φ⟩ => ⟨left.trans (φ.trans right.symm)⟩⟩

end MappingClasses
