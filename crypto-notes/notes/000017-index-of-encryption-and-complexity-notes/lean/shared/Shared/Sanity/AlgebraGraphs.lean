import Shared.Algebra.Graphs.Basic
import Shared.Algebra.Graphs.Cycles
import Shared.Algebra.Graphs.Mixing
import Shared.Algebra.Graphs.Planar
import Shared.Algebra.Graphs.Planar.Examples
import Shared.LinearAlgebra.MinMax

/-! # Graphs

Tests of multigraphs, cuts, expansion, matchings and planarity. Without loops and parallel edges the notions are Mathlib's,
the spectral gap is an eigenvalue of the Laplacian matrix, and `K₅` and `K₃,₃` are not planar. -/

noncomputable section

open Finset Matrix

namespace Shared.Sanity.AlgebraGraphs

open Multigraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {G : Multigraph V E}

/-! ## Multigraphs and cuts -/

omit [Fintype V] [DecidableEq V] in
/-- Every simple graph is a multigraph without loops or parallel edges. -/
theorem exists_toSimpleGraph_eq (G : SimpleGraph V) : ∃ H : Multigraph V G.edgeSet, H.IsSimple ∧ H.toSimpleGraph = G := by
  let H : Multigraph V G.edgeSet := ⟨fun e => (Quot.out e.1).1, fun e => (Quot.out e.1).2⟩
  have ends : H.ends = Subtype.val := funext fun e => Quot.out_eq e.1
  refine ⟨H, ⟨fun e => (G.mem_edgeSet.1 (show H.ends e ∈ _ from ends ▸ e.2)).ne, ends ▸ Subtype.val_injective⟩, ?_⟩
  rw [Multigraph.toSimpleGraph, ends, Subtype.range_val, G.fromEdgeSet_edgeSet]

/-- Without loops and parallel edges, the adjacency matrix is Mathlib's. -/
theorem adjMatrix_eq (h : G.IsSimple) : G.adjMatrix ℕ = G.toSimpleGraph.adjMatrix ℕ := by
  ext v w
  have count : G.adjMatrix ℕ v w = #{e | G.ends e = s(v, w)} ∨ v = w := by
    refine or_iff_not_imp_right.2 fun ne => ?_
    rw [G.adjMatrix_apply, card_filter]
    refine sum_congr rfl fun e _ => ?_
    simp only [G.ends_eq_iff]
    grind
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with adj
  · obtain ⟨⟨e, he⟩, ne⟩ := adj
    rw [count.resolve_right ne, card_eq_one]
    exact ⟨e, eq_singleton_iff_unique_mem.2 ⟨by simpa, fun f hf => h.2 ((mem_filter.1 hf).2.trans he.symm)⟩⟩
  · obtain rfl | ne := eq_or_ne v w
    · rw [G.adjMatrix_apply]
      exact sum_eq_zero fun e _ => by have := h.1 e; grind
    · rw [count.resolve_right ne, card_eq_zero, filter_eq_empty_iff]
      exact fun e _ he => adj ⟨⟨e, he⟩, ne⟩

/-- Without loops and parallel edges, the degree is Mathlib's. -/
theorem degree_eq (h : G.IsSimple) (v : V) : G.degree v = G.toSimpleGraph.degree v := by
  have := G.sum_adjMatrix (R := ℕ) v
  rw [adjMatrix_eq h] at this
  exact this.symm.trans (G.toSimpleGraph.degree_eq_sum_if_adj (R := ℕ) v).symm

/-- Without loops and parallel edges, the two ways to count the edges of a cut agree. -/
theorem card_cut_eq_cutSize (h : G.IsSimple) (S : Finset V) : #(G.cut S) = G.toSimpleGraph.cutSize S := by
  have := G.dotProduct_adjMatrix_mulVec (R := ℕ) (fun v => if v ∈ S then 1 else 0) fun v => if v ∈ Sᶜ then 1 else 0
  rw [adjMatrix_eq h] at this
  rw [SimpleGraph.cutSize_eq_sum, G.card_cut]
  refine (sum_congr rfl fun e _ => ?_).trans (this.symm.trans ?_)
  · by_cases G.tail e ∈ S <;> by_cases G.head e ∈ S <;> simp [*]
  · simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      sum_ite_mem, univ_inter]

/-- `cutSize` counts each edge with exactly one end in `S` once. -/
theorem cutSize_eq (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    H.cutSize S = #{e ∈ H.edgeFinset | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} := by
  rw [SimpleGraph.cutSize_eq_card_interedges]
  refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq e => ?_) fun e he => ?_
  · rw [SimpleGraph.mem_interedges_iff, mem_compl] at hp
    exact mem_filter.2 ⟨by simpa using hp.2.2, _, hp.1, _, hp.2.1, rfl⟩
  · rw [SimpleGraph.mem_interedges_iff, mem_compl] at hp hq
    obtain h | h := Sym2.eq_iff.1 e
    · exact Prod.ext h.1 h.2
    · exact absurd (h.1 ▸ hp.1) hq.2.1
  · obtain ⟨he, u, hu, v, hv, rfl⟩ := mem_filter.1 he
    exact ⟨(u, v), by simpa [SimpleGraph.mem_interedges_iff, hu, hv] using he, rfl⟩

/-- Each edge of a cut is counted once: four edges join two vertices of `K₄` to the other two. -/
theorem cutSize_top : (⊤ : SimpleGraph (Fin 4)).cutSize {0, 1} = 4 := by
  rw [SimpleGraph.cutSize_eq_sum]
  decide

/-- One vertex with one loop has degree two, an empty cut and a cycle of length one. -/
theorem loop_example :
    let G : Multigraph Unit Unit := ⟨id, id⟩
    G.IsRegularOfDegree 2 ∧ G.cut {()} = ∅ ∧ G.adjMatrix ℕ () () = 2 ∧ ¬G.IsAcyclic := by
  refine ⟨fun v => by simp [Multigraph.degree_eq], by ext; simp, by simp [adjMatrix_apply], fun h => ?_⟩
  exact h 1 (hasCycleOfLength_one_iff.2 ⟨(), rfl⟩)

/-! ## Expansion -/

/-- The Laplacian matrix of a multigraph. -/
def laplacian (G : Multigraph V E) : Matrix V V ℝ := diagonal (fun v => (G.degree v : ℝ)) - G.adjMatrix ℝ

/-- Without loops and parallel edges, the Laplacian matrix is Mathlib's. -/
theorem laplacian_eq (h : G.IsSimple) : laplacian G = G.toSimpleGraph.lapMatrix ℝ := by
  ext v w
  have : G.adjMatrix ℝ v w = (G.adjMatrix ℕ v w : ℕ) := rfl
  simp [laplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, degree_eq h, this, adjMatrix_eq h]

/-- The spectral gap is the second smallest eigenvalue of the Laplacian matrix. -/
theorem hasSpectralGap_iff (two : 2 ≤ Fintype.card V) {γ : ℝ} :
    G.HasSpectralGap γ ↔ γ ≤ (laplacian G).nthEigenvalue (Fintype.card V - 2) := by
  have herm : (laplacian G).IsHermitian :=
    (isHermitian_diagonal _).sub ((conjTranspose_eq_transpose_of_trivial _).trans G.transpose_adjMatrix)
  have form (x : V → ℝ) : x ⬝ᵥ laplacian G *ᵥ x = ∑ e, (x (G.tail e) - x (G.head e)) ^ 2 := by
    rw [G.sum_sq_sub, laplacian, sub_mulVec, dotProduct_sub]
    simp [dotProduct, mulVec_diagonal, mul_left_comm]
  let total : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, LinearMap.proj v
  have total_apply (x) : total x = ∑ v, x v := by simp [total]
  have pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  rw [herm.le_nthEigenvalue_iff (by omega)]
  simp only [star_trivial, RCLike.re_to_real, form, ← dotProduct_self_eq_l2Norm_sq]
  refine ⟨fun h => ⟨LinearMap.ker total, ?_, fun x hx => h x ((total_apply x).symm.trans hx)⟩, fun ⟨W, dim, h⟩ x hx => ?_⟩
  · have := total.finrank_range_add_finrank_ker
    have := (LinearMap.range total).finrank_le
    simp only [Module.finrank_self, Module.finrank_fintype_fun_eq_card] at *
    omega
  obtain hγ | hγ := le_or_gt γ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hγ (sum_nonneg fun _ _ => mul_self_nonneg _)).trans (by positivity)
  have one : (1 : V → ℝ) ∉ W := fun mem => by
    have := h 1 mem
    simp [dotProduct] at this
    nlinarith
  have top : W ⊔ Submodule.span ℝ {1} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have := Submodule.finrank_lt_finrank_of_lt (s := W) (t := W ⊔ Submodule.span ℝ {1})
      (lt_of_le_of_ne le_sup_left fun e => one (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨w, hw, _, mem, e⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 mem
  obtain rfl : w = x - c • 1 := eq_sub_of_add_eq e
  have := h _ hw
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, sub_sub_sub_cancel_right] at this
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hγ.le) this
  have : x ⬝ᵥ 1 = 0 := by simpa [dotProduct] using hx
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, dotProduct_comm 1 x, this, smul_eq_mul]
  nlinarith [mul_self_nonneg c, show (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V by simp [dotProduct]]

/-- A graph that expands is connected. -/
theorem preconnected_of_isEdgeExpander {h : ℝ} (pos : 0 < h) (expands : G.IsEdgeExpander h) : G.toSimpleGraph.Preconnected := by
  have small (S : Finset V) (ne : S.Nonempty) (half : 2 * #S ≤ Fintype.card V) : (G.cut S).Nonempty :=
    card_pos.1 (by exact_mod_cast (mul_pos pos (Nat.cast_pos.2 ne.card_pos)).trans_le (expands S half))
  refine G.preconnected_iff_cut_nonempty.2 fun S u hu v hv => ?_
  have := card_add_card_compl S
  obtain half | half := le_total (2 * #S) (Fintype.card V)
  · exact small S ⟨u, hu⟩ half
  · exact G.cut_compl S ▸ small Sᶜ ⟨v, mem_compl.2 hv⟩ (by omega)

/-- With two or more vertices, the expansion is at most the degree of any vertex. -/
theorem le_degree_of_isEdgeExpander {h : ℝ} (two : 2 ≤ Fintype.card V) (expands : G.IsEdgeExpander h) (v : V) :
    h ≤ G.degree v := by
  have := G.sum_degree_eq {v}
  rw [sum_singleton] at this
  exact le_trans (by simpa using expands {v} (by simpa)) (by exact_mod_cast (by omega : #(G.cut {v}) ≤ G.degree v))

/-- With at most one vertex, the conditions of expansion are empty. -/
theorem expands_of_subsingleton [Subsingleton V] (c : ℝ) : G.IsEdgeExpander c ∧ G.HasSpectralGap c := by
  have := Fintype.card_le_one_iff_subsingleton.2 ‹_›
  refine ⟨fun S hS => by simp [show #S = 0 by omega], fun x hx => ?_⟩
  obtain rfl : x = 0 := funext fun v => (Fintype.sum_subsingleton x v).symm.trans hx
  simp

/-- `IsSpectralExpander` is two-sided: for a bipartite graph of positive degree `d`, the bound is at least `d`. -/
theorem le_of_bipartite [Nonempty V] {d : ℕ} {μ : ℝ} (pos : 0 < d) (h : G.IsSpectralExpander d μ) (c : V → Bool)
    (hc : ∀ e, c (G.tail e) ≠ c (G.head e)) : d ≤ μ := by
  let x (v : V) : ℝ := if c v then 1 else -1
  have opposite (e) : x (G.head e) = -x (G.tail e) := by
    have := hc e
    cases h₁ : c (G.tail e) <;> cases h₂ : c (G.head e) <;> simp_all [x]
  have sq (v) : x v * x v = 1 := by unfold x; split_ifs <;> simp
  have zero : ∑ v, x v = 0 := by
    have := G.sum_degree_mul x
    simp only [h.regular _, opposite, add_neg_cancel, sum_const_zero, ← mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_pos.2 pos).ne'
  have edges : (Fintype.card V * d : ℝ) = 2 * Fintype.card E := by
    have := G.sum_degrees_eq_twice_card_edges
    simp only [h.regular _, sum_const, card_univ, smul_eq_mul] at this
    exact_mod_cast this
  have := h.bound x zero
  rw [G.dotProduct_adjMatrix_mulVec] at this
  simp only [opposite, mul_neg, neg_mul, sq, dotProduct, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  nlinarith [neg_le_abs (Fintype.card E * (-1 + -1) : ℝ)]

/-- Expansion by the factor 1 on all sets, which is Hall's condition, holds exactly if the left vertices can be matched to
distinct neighbors. -/
theorem isExpander_iff_hall {L R : Type*} [Fintype L] (N : L → Finset R) :
    Bipartite.IsExpander N (Fintype.card L) 1 ↔ ∃ f : L → R, f.Injective ∧ ∀ i, f i ∈ N i := by
  classical
  rw [← all_card_le_biUnion_card_iff_exists_injective]
  refine forall_congr' fun S => ?_
  rw [Bipartite.neighbors_eq, one_mul, Nat.cast_le, Nat.cast_le]
  exact ⟨fun h => h (card_le_univ S), fun h _ => h⟩

/-- For `1 ≤ r` the factor of expansion is at most the degree of any left vertex. For `r < 1` the condition is empty. -/
theorem bipartite_range {L R : Type*} (N : L → Finset R) {r c : ℝ} :
    (1 ≤ r → Bipartite.IsExpander N r c → ∀ i, c ≤ #(N i)) ∧ (r < 1 → Bipartite.IsExpander N r c) := by
  classical
  refine ⟨fun hr h i => by simpa [Bipartite.neighbors_eq] using h {i} (by simpa), fun hr S hS => ?_⟩
  have : #S < 1 := by exact_mod_cast hS.trans_lt hr
  simp [show #S = 0 by omega]

/-- Disjoint neighborhoods of size one expand by the factor one, and two equal neighborhoods have no unique neighbor. -/
theorem bipartite_examples (r : ℝ) :
    Bipartite.IsBoundaryExpander (fun i : ℕ => ({i} : Finset ℕ)) r 1 ∧
      ∀ c > (0 : ℝ), ¬Bipartite.IsBoundaryExpander (fun _ : Bool => ({0, 1} : Finset ℕ)) 2 c := by
  refine ⟨fun S _ => ?_, fun c pos h => ?_⟩
  · rw [one_mul, show Bipartite.uniqueNeighbors (fun i : ℕ => ({i} : Finset ℕ)) S = S by
      ext v; simp +contextual [ExistsUnique]]
  · have := h univ (by simp)
    rw [show Bipartite.uniqueNeighbors (fun _ : Bool => ({0, 1} : Finset ℕ)) univ = ∅ by
      ext v; simp [ExistsUnique]; tauto] at this
    simp at this
    linarith

/-! ## Matchings and planarity -/

/-- The empty set is a matching, two edges at one vertex are not, the complete graph on four vertices has a perfect
matching, and the triangle has none. -/
theorem matching_examples :
    (⊤ : SimpleGraph (Fin 3)).IsMatching ∅ ∧ ¬(⊤ : SimpleGraph (Fin 3)).IsMatching {s(0, 1), s(1, 2)} ∧
      (⊤ : SimpleGraph (Fin 4)).IsPerfectMatching {s(0, 1), s(2, 3)} ∧ ∀ M, ¬(⊤ : SimpleGraph (Fin 3)).IsPerfectMatching M := by
  refine ⟨by simp [SimpleGraph.isMatching_iff], fun h => ?_, ?_, fun M ⟨H, h, _⟩ => absurd h.even_card (by decide)⟩
  · exact absurd ((SimpleGraph.isMatching_iff.1 h).2 s(0, 1) (by simp) s(1, 2) (by simp) 1 (by simp) (by simp)) (by decide)
  · simp only [SimpleGraph.isPerfectMatching_iff, SimpleGraph.isMatching_iff, Set.subset_def, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    decide

omit [DecidableEq V] in
/-- A complete graph has a perfect matching exactly if the number of its vertices is even. -/
theorem exists_isPerfectMatching_top_iff : (∃ M, (⊤ : SimpleGraph V).IsPerfectMatching M) ↔ Even (Fintype.card V) := by
  classical
  refine ⟨fun ⟨_, _, h, _⟩ => h.even_card, fun h => ?_⟩
  obtain ⟨M, hM, hM'⟩ := ((SimpleGraph.IsClique.even_iff_exists_isMatching (G := (⊤ : SimpleGraph V)) (u := Set.univ)
    (fun _ _ _ _ ne => ne) Set.finite_univ).1 (by simpa [Set.ncard_univ] using h))
  exact ⟨_, M, ⟨hM', fun v => hM ▸ Set.mem_univ v⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- Planarity passes to every graph that embeds as a subgraph, so it does not depend on the names of the vertices. -/
theorem isPlanar_of_copy {W : Type*} {H : SimpleGraph V} {K : SimpleGraph W} (f : K →g H) (hf : Function.Injective f)
    (h : H.IsPlanar) : K.IsPlanar :=
  let ⟨D⟩ := h
  ⟨D.point ∘ f, fun e => D.arc (f.mapEdgeSet e), D.point_injective.comp hf, fun _ => D.arc_continuous _,
    fun e => (D.arc_ends _).trans (Sym2.map_map e.1), fun _ t ht _ => D.arc_ne_point _ t ht _,
    fun _ _ t ht t' ht' eq => (D.no_crossing _ _ t ht t' ht' eq).imp_left fun e => SimpleGraph.Hom.mapEdgeSet.injective f hf e⟩

/-- A complete graph is planar exactly if it has at most four vertices. -/
theorem isPlanar_top_iff {n : ℕ} : (⊤ : SimpleGraph (Fin n)).IsPlanar ↔ n ≤ 4 := by
  have incl {a b : ℕ} (h : a ≤ b) : (⊤ : SimpleGraph (Fin b)).IsPlanar → (⊤ : SimpleGraph (Fin a)).IsPlanar :=
    isPlanar_of_copy ⟨Fin.castLE h, fun ne => (Fin.castLE_injective h).ne ne⟩ (Fin.castLE_injective h)
  exact ⟨fun h => not_lt.1 fun five => SimpleGraph.not_isPlanar_top_fin_five (incl five h),
    fun h => incl h SimpleGraph.isPlanar_top_fin_four⟩

open Filter VanKampen in
/-- The complete bipartite graph with three vertices on each side is not planar, although it has fewer than `3 n - 6` edges. -/
theorem not_isPlanar_three_three : ¬(completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanar := by
  rintro ⟨D⟩
  have joined (i j : Fin 3) : JoinedIn (D.picture {.inl i, .inr j}) (D.point (.inl i)) (D.point (.inr j)) :=
    D.joinedIn_of_adj (by simp) (by simp) (by simp)
  have mem (i j t) : (joined i j).somePath.extend t ∈ D.picture {.inl i, .inr j} := (joined i j).somePath_mem _
  have parity (i j k l) (h : i ≠ k ∧ j ≠ l) := rayCrossings_of_disjoint (joined i j).somePath.continuous_extend
    (joined k l).somePath.continuous_extend fun s t e =>
      Set.disjoint_left.1 (D.disjoint_picture (by simp [h.1, h.2, h.1.symm, h.2.symm])) (mem i j s) (e ▸ mem k l t)
  obtain ⟨N, parity⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    eventually_all.2 fun l => eventually_all.2 (parity i j k l)).exists
  simp only [Path.extend_zero, Path.extend_one] at parity
  have flip (j l : Fin 3) (h : j ≠ l := by decide) :
      side (D.point (.inr l) - D.point (.inr j)) = 1 - side (D.point (.inr j) - D.point (.inr l)) := by
    rw [← side_neg (sub_ne_zero.2 (D.point_injective.ne (by simpa))), neg_sub]
  have p (i j k l : Fin 3) (h : i ≠ k ∧ j ≠ l := by decide) := parity i j k l h
  -- Add up the 18 pairs of edges with no common end. Every crossing is counted twice, but the total is odd.
  have two : (2 : ZMod 2) = 0 := rfl
  have four : (4 : ZMod 2) = 0 := rfl
  have six : (6 : ZMod 2) = 0 := rfl
  refine absurd (?_ : (0 : ZMod 2) = 9) (by decide)
  linear_combination (norm := (ring_nf; simp [two, four, six]))
    p 0 0 1 1 + p 0 0 1 2 + p 0 1 1 0 + p 0 1 1 2 + p 0 2 1 0 + p 0 2 1 1 +
    p 0 0 2 1 + p 0 0 2 2 + p 0 1 2 0 + p 0 1 2 2 + p 0 2 2 0 + p 0 2 2 1 +
    p 1 0 2 1 + p 1 0 2 2 + p 1 1 2 0 + p 1 1 2 2 + p 1 2 2 0 + p 1 2 2 1 +
    3 * flip 0 1 + 3 * flip 0 2 + 3 * flip 1 2

end Shared.Sanity.AlgebraGraphs
