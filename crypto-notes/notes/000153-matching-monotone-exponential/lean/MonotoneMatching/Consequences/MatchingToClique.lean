import MonotoneMatching.Circuits.Building
import MonotoneMatching.Graph.Hardness

/-!
# Matching reduces to clique

Partition the left side of a graph `Γ` into `k` parts. A perfect matching consists of one matching for each part, chosen so that
these `k` matchings are pairwise compatible. In other words, they form a clique.

A part may be empty. Its one matching is then compatible with all others, which takes the place of the paper's second reduction.
-/

namespace MonotoneMatching

open Finset

/-- A clique with `|K|` vertices can be indexed by `K`. -/
theorem exists_isNClique_iff {W K : Type} [Fintype K] (G : SimpleGraph W) :
    (∃ s, G.IsNClique (Fintype.card K) s) ↔ ∃ x : K → W, ∀ i j, i ≠ j → G.Adj (x i) (x j) := by
  have copy : (∃ s, G.IsNClique (Fintype.card K) s) ↔ (⊤ : SimpleGraph K).IsContained G :=
    not_iff_not.1 (not_exists.trans SimpleGraph.cliqueFree_iff_top_free)
  refine copy.trans ⟨fun ⟨x⟩ => ⟨x, fun _ _ ne => x.toHom.map_adj ne⟩, fun ⟨x, adj⟩ => ?_⟩
  exact ⟨⟨x, adj _ _⟩, SimpleGraph.Hom.injective_of_top_hom _⟩

variable {V K : Type} {Γ X : BipartiteGraph V} {part : V → K}

/-- One part of the left side, with a choice of a neighbor for each of its vertices. -/
abbrev Piece (Γ : BipartiteGraph V) (part : V → K) : Type := Σ i : K, ∀ u : {u // part u = i}, {w | (u.1, w) ∈ Γ}

namespace Piece

/-- The chosen edges. -/
def edges (p : Piece Γ part) : BipartiteGraph V := Set.range fun u => (u.1, (p.2 u).1)

theorem edges_subset (p : Piece Γ part) : p.edges ⊆ Γ := Set.range_subset_iff.2 fun u => (p.2 u).2

/-- The two pieces belong to different parts, and together they form a matching. -/
def Compatible (p q : Piece Γ part) : Prop := p.1 ≠ q.1 ∧ Set.InjOn Prod.snd (p.edges ∪ q.edges)

theorem Compatible.symm {p q : Piece Γ part} (h : p.Compatible q) : q.Compatible p :=
  ⟨h.1.symm, Set.union_comm .. ▸ h.2⟩

/-- If the degree is bounded, there are few pieces. -/
theorem card_le [Fintype V] [Fintype K] {Δ : ℕ} (degree : DegreeAtMost Γ Δ) :
    Nat.card (Piece Γ part) ≤ ∑ i, Δ ^ Nat.card {u // part u = i} := by
  classical
  simp only [Nat.card_sigma, Nat.card_pi]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.card_eq_fintype_card (α := {u // part u = i})]
  exact prod_le_pow_card _ _ _ fun u _ => (degreeAtMost_iff.1 degree).1 u

end Piece

/-- **A perfect matching is a clique of pieces.** -/
theorem hasPerfectMatching_iff_pieces [Finite V] [Finite K] [Nontrivial K] (inside : X ⊆ Γ) : HasPerfectMatching X ↔
    ∃ p : K → Piece Γ part, (∀ i, (p i).edges ⊆ X) ∧ ∀ i j, i ≠ j → (p i).Compatible (p j) := by
  rw [hasPerfectMatching_iff]
  constructor
  · rintro ⟨σ, edges⟩
    refine ⟨fun i => ⟨i, fun u => ⟨σ u, inside (edges u)⟩⟩, fun i => Set.range_subset_iff.2 fun u => edges u,
      fun i j ne => ⟨ne, ?_⟩⟩
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) _ (⟨u', rfl⟩ | ⟨u', rfl⟩) eq <;> exact Prod.ext (σ.injective eq) eq
  · rintro ⟨p, present, compatible⟩
    -- The pieces belong to different parts, so every part has one.
    have onto : Function.Surjective fun i => (p i).1 :=
      Finite.injective_iff_surjective.1 fun i j eq => by_contra fun ne => (compatible i j ne).1 eq
    have covered (u) : ∃ w i, (u, w) ∈ (p i).edges := let ⟨i, hi⟩ := onto (part u); ⟨_, i, ⟨u, hi.symm⟩, rfl⟩
    choose σ owner chosen using covered
    have matching (i j) : Set.InjOn Prod.snd ((p i).edges ∪ (p j).edges) := by
      obtain rfl | ne := eq_or_ne i j
      · obtain ⟨j, ne⟩ := exists_ne i
        exact (compatible j i ne).2.mono (by simp)
      · exact (compatible i j ne).2
    have inj : Function.Injective σ := fun u u' eq =>
      congrArg Prod.fst (matching _ _ (.inl (chosen u)) (.inr (chosen u')) eq)
    exact ⟨.ofBijective σ (Finite.injective_iff_bijective.1 inj), fun u => present _ (chosen u)⟩

/-- **The reduction.** Identify the pieces with distinct vertices. In a circuit for clique, replace the variable of each
compatible pair by the AND of its edges, and all other variables by 0. -/
theorem MonotoneCircuit.DecidesClique.exists_circuit_matching {W : Type} [Finite V] [Fintype K] [Nontrivial K]
    {C : MonotoneCircuit (Sym2 W)} (decides : C.DecidesClique (Fintype.card K)) (vertex : Piece Γ part ↪ W) :
    ∃ C' : MonotoneCircuit (V × V), C'.DecidesWithin Γ HasPerfectMatching ∧ C'.size = Γ.ncard + C.size := by
  let compatible : SimpleGraph W :=
    { Adj := fun a b => ∃ p q, p.Compatible q ∧ vertex p = a ∧ vertex q = b
      symm.symm := fun _ _ ⟨p, q, h, hp, hq⟩ => ⟨q, p, h.symm, hq, hp⟩
      loopless.irrefl := fun _ ⟨p, q, h, hp, hq⟩ => h.1 (congrArg _ (vertex.injective (hp.trans hq.symm))) }
  let term (z : Sym2 W) : Set (V × V) := {e | ∃ p, vertex p ∈ z ∧ e ∈ p.edges}
  obtain ⟨C', substituted, size⟩ := C.exists_substitute_ands compatible.edgeSet term fun _ _ ⟨p, _, he⟩ => p.edges_subset he
  refine ⟨C', fun X inside => (substituted X).trans ?_, size⟩
  -- The circuit for clique is run on the graph of the compatible pieces whose edges are all present.
  let G : SimpleGraph W :=
    { Adj := fun a b => compatible.Adj a b ∧ term s(a, b) ⊆ X
      symm.symm := fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩
      loopless.irrefl := fun _ h => compatible.irrefl h.1 }
  have input : {z | z ∈ compatible.edgeSet ∧ term z ⊆ X} = G.edgeSet :=
    Set.ext <| Sym2.ind fun a b => by simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, G]
  dsimp only
  rw [input, decides, exists_isNClique_iff, hasPerfectMatching_iff_pieces (part := part) inside]
  constructor
  · rintro ⟨x, adj⟩
    have piece (i) : ∃ p, vertex p = x i ∧ p.edges ⊆ X := by
      obtain ⟨j, ne⟩ := exists_ne i
      obtain ⟨⟨p, -, -, hp, -⟩, present⟩ := adj i j ne.symm
      exact ⟨p, hp, fun e he => present ⟨p, by simp [hp], he⟩⟩
    choose p named present using piece
    refine ⟨p, present, fun i j ne => ?_⟩
    obtain ⟨q, q', h, hq, hq'⟩ := (adj i j ne).1
    rwa [vertex.injective ((named i).trans hq.symm), vertex.injective ((named j).trans hq'.symm)]
  · rintro ⟨p, present, h⟩
    refine ⟨fun i => vertex (p i), fun i j ne => ⟨⟨_, _, h i j ne, rfl, rfl⟩, fun e ⟨q, hq, he⟩ => ?_⟩⟩
    obtain eq | eq := Sym2.mem_iff.1 hq <;> exact present _ (vertex.injective eq ▸ he)

end MonotoneMatching
