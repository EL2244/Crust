import Bisection.Background.Acyclic
import FiveNGates.Moves.Statement

/-!
# The moves in one coloring of the tree

A party adds a selected cluster of the other color if its boundary vertices are XOR gates and its center, if it has one,
is a fork. It drops a cluster of its own color if the kinds are the other way around. This file has the part of
Lemma 9.6 that involves no chance: each move gains at least two (Step 3).
-/

noncomputable section

namespace FiveNGates

open Finset
open Bisection (tree starAt IsCluster IsBoundary adj_iff_step tree_isAcyclic)

/-- The vertices of the infinite cubic tree. -/
abbrev Node : Type := Bisection.Vertex

/-! ## Stars and pairs -/

section
variable {color : Node → Bool} {u v : Node} {K : Set Node}

/-- A cluster has one color, and each of its vertices is a boundary vertex or the center. -/
theorem of_mem_cluster (h : IsCluster color K) (hu : u ∈ K) (hv : v ∈ K) :
    color u = color v ∧ (IsBoundary color v ∨ K = starAt v) := by
  cases h with
  | pair _ same left right => obtain rfl | rfl := hu <;> obtain rfl | rfl := hv <;> simp [*]
  | star around =>
    simp only [starAt, Set.mem_insert_iff, SimpleGraph.mem_neighborSet] at hu hv
    obtain rfl | hu := hu <;> obtain rfl | hv := hv <;> simp [*]

/-- The two vertices of a pair are boundary vertices of one color. -/
theorem of_pair (h : IsCluster color {u, v}) : color u = color v ∧ IsBoundary color v := by
  refine (of_mem_cluster h (.inl rfl) (.inr rfl)).imp_right (·.resolve_right fun eq => ?_)
  obtain ⟨i, ne⟩ := v.step_injective.exists_ne u
  exact (eq.symm.subset (.inr (v.adj_step i))).elim ne (v.step_ne i)

/-- The neighbors of the center of a star are boundary vertices of its color. -/
theorem of_star (h : IsCluster color (starAt u)) (adj : tree.Adj u v) : color u = color v ∧ IsBoundary color v := by
  refine (of_mem_cluster h (.inl rfl) (.inr adj)).imp_right (·.resolve_right fun eq => ?_)
  obtain ⟨i, ne⟩ := v.step_injective.exists_ne u
  -- The tree has no triangle.
  exact tree_isAcyclic.cliqueFree le_rfl _ (SimpleGraph.is3Clique_triple_iff.2
    ⟨adj, (eq.symm.subset (.inr (v.adj_step i))).resolve_left ne, v.adj_step i⟩)

theorem sum_of_isBoundary (h : IsBoundary color v) : ∑ i, ind (color (v.step i) ≠ color v) = 1 := by
  obtain ⟨u, ⟨adj, ne⟩, unique⟩ := h
  obtain ⟨j, rfl⟩ := adj_iff_step.1 adj
  exact (sum_congr rfl fun i _ => ind_congr
    ⟨fun h => v.step_injective (unique _ ⟨v.adj_step i, h⟩), fun eq => eq ▸ ne⟩).trans (sum_ind_eq j)

end

/-! ## The moves -/

/-- XOR gates and forks exchanged. -/
def Kind.opposite : Kind → Kind
  | xor => fork | fork => xor | other => other

/-- The color of the clusters that party `ς` moves, if their boundary vertices are of this kind. -/
def Kind.movedColor (ς : Bool) : Kind → Bool
  | xor => !ς
  | _ => ς

/-- A coloring of the tree with some selected stars and pairs, of which no two of different colors touch. -/
structure Picture where
  color : Node → Bool
  Selected : Set Node → Prop
  isCluster : ∀ K, Selected K → IsCluster color K
  apart : ∀ K K', Selected K → Selected K' → ∀ u ∈ K, ∀ v ∈ K', tree.Adj u v → color u = color v

namespace Picture

variable (p : Picture) (kind : Node → Kind) (ς : Bool)

/-- Party `ς` moves the pair of `v` and `u`. -/
def MovedPair (v u : Node) : Prop :=
  (kind v ≠ .other ∧ kind u = kind v) ∧ p.Selected {u, v} ∧ p.color v = (kind v).movedColor ς

/-- Party `ς` moves the star with the center `v`. -/
def MovedStar (v : Node) : Prop :=
  (kind v ≠ .other ∧ ∀ u, tree.Adj v u → kind u = (kind v).opposite) ∧
    p.Selected (starAt v) ∧ p.color v = (kind v).opposite.movedColor ς

/-- The vertex `v` is moved as a boundary vertex of a cluster that contains its neighbor `u`. -/
def MovedWith (v u : Node) : Prop := p.MovedPair kind ς v u ∨ p.MovedStar kind ς u

/-- The vertex `v` lies in a cluster that party `ς` moves. -/
def Moved (v : Node) : Prop := p.MovedStar kind ς v ∨ ∃ u, tree.Adj v u ∧ p.MovedWith kind ς v u

/-- The region of party `ς` on the tree. -/
def Holds (v : Node) : Prop := p.color v = ς ↔ ¬p.Moved kind ς v

/-- The move of `v` takes the edge to `u` out of the cut. -/
def Heals (v u : Node) : Prop := p.Moved kind ς v ∧ p.color u ≠ p.color v

/-- The move of `v` puts the edge to `u` into the cut. -/
def Breaks (v u : Node) : Prop := p.Moved kind ς v ∧ p.color u = p.color v ∧ ¬p.Moved kind ς u

/-- By how much the move of `v` shrinks the cut at the edge to `u`. -/
def gain (v u : Node) : ℝ := ind (p.Heals kind ς v u) - ind (p.Breaks kind ς v u)

/-- By how much the move of `v` raises the sum of the signs in the region, minus the size of its cut. Without codes and
inner gates, this quantity is twice the number of hidden bits. -/
def vertexGain (v : Node) : ℝ :=
  (kind v).sign * (ind (p.Holds kind ς v) - ind (p.color v = ς)) + ∑ i, p.gain kind ς v (v.step i)

variable {p kind ς} {u v : Node}

theorem MovedWith.boundary (h : p.MovedWith kind ς v u) (adj : tree.Adj v u) :
    p.color u = p.color v ∧ IsBoundary p.color v :=
  h.elim (fun pair => of_pair (p.isCluster _ pair.2.1)) fun star => of_star (p.isCluster _ star.2.1) adj.symm

theorem MovedWith.moved_neighbor (h : p.MovedWith kind ς v u) (adj : tree.Adj v u) : p.Moved kind ς u := by
  have same := (h.boundary adj).1
  obtain ⟨⟨movable, kinds⟩, selected, color⟩ | star := h
  · refine .inr ⟨v, adj.symm, .inl ⟨⟨kinds ▸ movable, kinds.symm⟩, Set.pair_comm u v ▸ selected, ?_⟩⟩
    rw [same, kinds, color]
  · exact .inl star

/-- A moved boundary vertex is an XOR gate that the party takes, or a fork that it gives up. -/
theorem MovedWith.kind_color (h : p.MovedWith kind ς v u) (adj : tree.Adj v u) :
    kind v ≠ .other ∧ p.color v = (kind v).movedColor ς := by
  have same := (h.boundary adj).1
  obtain ⟨⟨movable, -⟩, -, color⟩ | ⟨⟨movable, kinds⟩, -, color⟩ := h
  · exact ⟨movable, color⟩
  · rw [kinds v adj.symm, ← same]
    exact ⟨by cases h : kind u <;> simp [h, Kind.opposite] at movable ⊢, color⟩

theorem Moved.kind_ne (h : p.Moved kind ς v) : kind v ≠ .other :=
  h.elim (·.1.1) fun ⟨_, adj, h⟩ => (h.kind_color adj).1

theorem Moved.exists_selected (h : p.Moved kind ς v) : ∃ K, p.Selected K ∧ v ∈ K := by
  obtain star | ⟨u, adj, pair | star⟩ := h
  exacts [⟨_, star.2.1, .inl rfl⟩, ⟨_, pair.2.1, .inr rfl⟩, ⟨_, star.2.1, .inr adj.symm⟩]

/-- Neighbors that are both moved have the same color. -/
theorem Moved.color_eq (hu : p.Moved kind ς u) (hv : p.Moved kind ς v) (adj : tree.Adj u v) :
    p.color u = p.color v := by
  obtain ⟨K, hK, hu⟩ := hu.exists_selected
  obtain ⟨K', hK', hv⟩ := hv.exists_selected
  exact p.apart K K' hK hK' u hu v hv adj

/-- Only XOR gates and forks are ever moved. -/
theorem holds_of_other (h : kind v = .other) : p.Holds kind ς v ↔ p.color v = ς := by
  simp [Holds, show ¬p.Moved kind ς v from fun moved => moved.kind_ne h]

/-! ## The gain -/

/-- An edge does not lie both in a moved pair and in a moved star, since the kinds of its ends tell them apart. -/
theorem ind_movedWith (adj : tree.Adj v u) :
    ind (p.MovedWith kind ς v u) = ind (p.MovedPair kind ς v u) + ind (p.MovedStar kind ς u) := by
  by_cases pair : p.MovedPair kind ς v u
  · have : ¬p.MovedStar kind ς u := fun star => by
      have eq := star.1.2 v adj.symm
      have ne := pair.1.1
      rw [pair.1.2] at eq
      cases h : kind v <;> simp [h, Kind.opposite] at eq ne
    simp [MovedWith, pair, this]
  · simp [MovedWith, pair]

variable (p kind ς) in
/-- After the moves, an edge is cut if it was cut and is not healed, or if it is broken. The last two terms say which
way it is cut. -/
theorem cut_eq (adj : tree.Adj u v) : 2 * ind (p.Holds kind ς u ∧ ¬p.Holds kind ς v) =
    ind (p.color u ≠ p.color v) - p.gain kind ς u v - p.gain kind ς v u +
      ind (p.Holds kind ς u) - ind (p.Holds kind ς v) := by
  have apart := fun hu hv => Moved.color_eq (p := p) (kind := kind) (ς := ς) hu hv adj
  simp only [gain, Holds, Heals, Breaks]
  generalize p.Moved kind ς u = mu, p.Moved kind ς v = mv, p.color u = cu, p.color v = cv at apart ⊢
  by_cases hu : mu <;> by_cases hv : mv <;> cases cu <;> cases cv <;> cases ς <;> simp [hu, hv] at apart ⊢ <;> norm_num

/-- A moved boundary vertex gains one for each neighbor that it is moved with. -/
theorem MovedWith.le_vertexGain (h : p.MovedWith kind ς v u) (adj : tree.Adj v u) :
    ∑ i, ind (p.MovedWith kind ς v (v.step i)) ≤ p.vertexGain kind ς v := by
  have moved : p.Moved kind ς v := .inr ⟨u, adj, h⟩
  -- The party takes an XOR gate or gives up a fork, which is worth one.
  have one : (kind v).sign * (ind (p.Holds kind ς v) - ind (p.color v = ς)) = 1 := by
    obtain ⟨movable, color⟩ := h.kind_color adj
    cases h : kind v <;> simp [Holds, moved, color, h, Kind.movedColor, Kind.sign] at movable ⊢
  -- The one cut edge at `v` is healed, and an edge inside a moved cluster is not broken.
  have edge (i) (_ : i ∈ univ) : ind (p.MovedWith kind ς v (v.step i)) + 2 * ind (p.color (v.step i) ≠ p.color v) ≤
      p.gain kind ς v (v.step i) + 1 := by
    by_cases h : p.MovedWith kind ς v (v.step i)
    · simp [gain, Heals, Breaks, h, (h.boundary (v.adj_step i)).1, h.moved_neighbor (v.adj_step i)]
    · by_cases same : p.color (v.step i) = p.color v <;> norm_num [gain, Heals, Breaks, h, same, moved, ind_le_one]
  have edges := sum_le_sum edge
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_of_isBoundary (h.boundary adj).2, sum_const, card_univ,
    Fintype.card_fin, nsmul_one, Nat.cast_ofNat] at edges
  rw [vertexGain]
  linarith

/-- The center of a moved star loses one, and the edges at it stay uncut. -/
theorem MovedStar.le_vertexGain (center : p.MovedStar kind ς v) : -1 ≤ p.vertexGain kind ς v := by
  have moved : p.Moved kind ς v := .inl center
  have same (i) := (of_star (p.isCluster _ center.2.1) (v.adj_step i)).1.symm
  have also (i) : p.Moved kind ς (v.step i) := .inr ⟨v, (v.adj_step i).symm, .inr center⟩
  cases h : kind v <;> simp [vertexGain, gain, Holds, Heals, Breaks, moved, same, also, center.2.2, h, Kind.movedColor,
    Kind.sign, Kind.opposite]

variable (p kind ς) in
/-- **Each move gains at least two:** one at each end of a pair, and three at the boundary of a star against a loss of
one at its center. -/
theorem le_vertexGain (v : Node) :
    ∑ i, (ind (p.MovedPair kind ς v (v.step i)) + ind (p.MovedStar kind ς (v.step i))) - ind (p.MovedStar kind ς v) ≤
      p.vertexGain kind ς v := by
  simp only [← ind_movedWith (v.adj_step _)]
  by_cases boundary : ∃ u, tree.Adj v u ∧ p.MovedWith kind ς v u
  · obtain ⟨u, adj, h⟩ := boundary
    exact (sub_le_self _ (ind_nonneg _)).trans (h.le_vertexGain adj)
  have alone (i) : ¬p.MovedWith kind ς v (v.step i) := fun h => boundary ⟨_, v.adj_step i, h⟩
  by_cases center : p.MovedStar kind ς v
  · simpa [alone, center] using center.le_vertexGain
  · have fixed : ¬p.Moved kind ς v := not_or.2 ⟨center, boundary⟩
    simp [vertexGain, gain, Holds, Heals, Breaks, alone, center, fixed]

end Picture

end FiveNGates
