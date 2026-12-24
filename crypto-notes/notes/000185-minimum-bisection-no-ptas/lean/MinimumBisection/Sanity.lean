import MinimumBisection.Approximation
import MinimumBisection.Graphs.Gadget
import MinimumBisection.Graphs.NoIdealGadget
import MinimumBisection.Parity

/-!
# Checks on the definitions

The proof uses none of these. They show that the definitions measure what they should on small graphs, that the notion of
approximation can be met and can fail, and that mixing is a real condition.
-/

noncomputable section

namespace MinimumBisection.Sanity

open Complexity Constants Finset

/-! ## Cuts -/

/-- The complete graph on `n` vertices. -/
abbrev complete (n : ℕ) : Graph := ⟨n, ⊤⟩

/-- A cut edge is counted once: in a complete graph, the number of cut edges is the product of the sizes of the sides. -/
theorem edges_complete {n : ℕ} (S : (complete n).Cut) : S.edges = #S * #Sᶜ := by
  rw [Graph.Cut.edges, SimpleGraph.cutSize_eq_sum, sum_congr rfl fun v hv => sum_congr rfl fun w hw =>
    ite_eq_left ((SimpleGraph.top_adj v w).2 fun eq => mem_compl.1 hw (eq ▸ hv))]
  simp

/-- So every partition of a complete graph has sparsity 1. -/
theorem sparsity_complete {n : ℕ} {S : (complete n).Cut} (proper : S.IsProper) : S.sparsity = 1 := by
  rw [sparsity_eq, edges_complete, Nat.cast_mul]
  exact div_self (mod_cast (isProper_iff.1 proper).ne')

/-- A complete graph with at least one vertex is 3-regular exactly if it has four. -/
theorem isCubic_complete (n : ℕ) : (complete (n + 1)).IsCubic ↔ n = 3 := by
  have degree (v : Fin (n + 1)) : (⊤ : SimpleGraph (Fin (n + 1))).degree v = n := by simp
  exact ⟨fun h => (degree 0).symm.trans (by convert h 0), fun eq v => by convert (degree v).trans eq⟩

/-! ## Approximation -/

/-- The notion can be met with no hypothesis. On complete graphs all bisections are optimal, and the first half of the
vertices is one. -/
theorem complete_graphs_are_easy :
    CutProblem.ApproximableWithin ⟨fun G S => G.graph = ⊤ ∧ S.IsBisection, fun _ S => S.edges⟩ 1 := by
  refine ⟨fun G => univ.filter fun v : Fin G.n => v.val < G.n / 2, by polytime, ?_⟩
  rintro ⟨n, G⟩ S ⟨top, bisection⟩
  obtain rfl : G = ⊤ := top
  have half : Graph.Cut.IsBisection (G := complete n) (univ.filter fun v : Fin n => v.val < n / 2) := by
    rw [isBisection_iff] at bisection ⊢
    rw [Fin.card_filter_val_lt]
    simp only at bisection ⊢
    omega
  refine ⟨⟨rfl, half⟩, ?_⟩
  have sizes := (isBisection_iff.1 half).trans (isBisection_iff.1 bisection).symm
  simp only [one_mul, Nat.cast_le]
  rw [edges_complete, edges_complete, ← half, ← bisection, Nat.eq_of_mul_eq_mul_left two_pos sizes]

/-- It can also be met where the algorithm has to read the edges: among the cuts with one vertex on a side, a vertex of least
degree is optimal. -/
theorem least_degree_is_easy : CutProblem.ApproximableWithin ⟨fun _ S => #S = 1, fun _ S => S.edges⟩ 1 := by
  classical
  let Least (G : Graph) (v : Fin G.n) := ∀ w : Fin G.n, Graph.Cut.edges (G := G) {v} ≤ Graph.Cut.edges (G := G) {w}
  refine ⟨fun G => univ.filter fun v => Least G v ∧ ∀ w, Least G w → v.val ≤ w.val, by polytime, fun G S hS => ?_⟩
  obtain ⟨w, rfl⟩ := card_eq_one.1 hS
  obtain ⟨u, -, hu⟩ := exists_min_image univ (fun v => Graph.Cut.edges (G := G) {v}) ⟨w, mem_univ w⟩
  obtain ⟨v, hv, first⟩ := exists_min_image (univ.filter (Least G)) Fin.val ⟨u, by simpa [Least] using hu⟩
  have found : (univ.filter fun v => Least G v ∧ ∀ w, Least G w → v.val ≤ w.val) = {v} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at *
    exact ⟨fun h => Fin.ext (le_antisymm (h.2 v hv) (first x h.1)), fun h => h ▸ ⟨hv, first⟩⟩
  beta_reduce
  rw [found]
  exact ⟨card_singleton v, by simpa using (mem_filter.1 hv).2 w⟩

/-- No algorithm beats the optimum: a factor below 1 fails on the complete graph on four vertices. -/
theorem not_approximable_below_one {ρ : ℝ} (small : ρ < 1) : ¬minimumBisection.ApproximableWithin ρ ∧
    ¬cubicBisection.ApproximableWithin ρ ∧ ¬sparsestCut.ApproximableWithin ρ := by
  have four {S : (complete 4).Cut} (h : S.IsBisection) : S.edges = 4 := by
    have size : 2 * #S = 4 := isBisection_iff.1 h
    rw [edges_complete, ← h, show #S = 2 by omega]
  have bisection : Graph.Cut.IsBisection (G := complete 4) {0, 1} := isBisection_iff.2 (by decide)
  have proper : Graph.Cut.IsProper (G := complete 4) {0, 1} := isProper_iff.2 (by decide)
  refine ⟨fun ⟨A, _, good⟩ => ?_, fun ⟨A, _, good⟩ => ?_, fun ⟨A, _, good⟩ => ?_⟩
  · obtain ⟨feasible, cheap⟩ := good _ _ bisection
    simp only [minimumBisection, four feasible, four bisection, Nat.cast_ofNat] at cheap
    linarith
  · obtain ⟨feasible, cheap⟩ := good _ _ ⟨(isCubic_complete 3).2 rfl, bisection⟩
    simp only [cubicBisection, four feasible.2, four bisection, Nat.cast_ofNat] at cheap
    linarith
  · obtain ⟨feasible, cheap⟩ := good _ _ proper
    simp only [sparsestCut, sparsity_complete feasible, sparsity_complete proper, Rat.cast_one] at cheap
    linarith

/-- The circuit with no input and no gate whose output is the constant `c`. -/
def constant (c : F2) : BooleanCircuit := ⟨0, 0, {op := Fin.elim0, left := Fin.elim0, right := Fin.elim0, out _ := .inr (.inl c)}⟩

/-- A reduction has to read the circuit: both cases occur, and no graph and threshold serve for both. -/
theorem constant_map_fails {ε : ℝ} (nonneg : 0 ≤ ε) (G : Graph) (b : ℕ) :
    ¬∀ C : BooleanCircuit, (C ∈ CircuitSAT → ∃ S : G.Cut, S.IsBisection ∧ S.edges ≤ b) ∧
      (C ∉ CircuitSAT → ∀ S : G.Cut, S.IsBisection → (1 + ε) * b < S.edges) := fun spec => by
  obtain ⟨S, bisection, cheap⟩ := (spec (constant 1)).1 ⟨Fin.elim0, rfl⟩
  have large := (spec (constant 0)).2 (fun ⟨_, accepts⟩ => zero_ne_one (α := F2) accepts) S bisection
  have cheap : (S.edges : ℝ) ≤ b := mod_cast cheap
  linarith [mul_nonneg nonneg (Nat.cast_nonneg (α := ℝ) b)]

/-! ## Gadgets -/

/-- The gadget of Figure 1 costs 4 if the four variables agree, and 6 otherwise. -/
theorem figure_one : (List.range 5).map (gadgetCost 4 0) = [4, 6, 6, 6, 4] := by decide

/-- A single edge between two variables. -/
def edge : WeightedGraph (Fin 2 ⊕ ZMod 2 ⊕ Empty) where
  weight _ := 1
  edges c d := if c = .inl 0 ∧ d = .inl 1 then 1 else 0

/-- It is an ideal gadget for `a + b = 0`, so `not_ideal` cannot be extended to two variables. -/
theorem edge_is_ideal (A : Fin 2 → ZMod 2) : edge.cost A = if ∑ i, A i = 0 then 0 else 1 := by
  have bits : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  rw [WeightedGraph.cost, ciInf_unique]
  simp [WeightedGraph.cut, edge, Fintype.sum_sum_type, bits]

/-! ## Mixing -/

/-- The pairs mix perfectly if the two variables of an equation are independent. -/
theorem independent_pairs_mix {U : Type} [Fintype U] [Nonempty U] :
    PairsMix (law fun p : U × U => ⟨2, ![p.1, p.2], 0⟩) 0 := fun A => by
  have μ : ((unif U).ex fun u => bitSign (A u)) = mean A := ex_unif ..
  have one : pairs 2 = {(0, 1)} := by decide
  simp [one, ex_unif_pair, bitSign_add, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, μ, sq]

/-- They do not mix if each equation reads one of two blocks: set one block to zeros and the other to ones. -/
theorem blocks_do_not_mix {ε : ℝ} (mix : PairsMix (law fun b : ZMod 2 => ⟨2, ![(b, 0), (b, (1 : ZMod 2))], 0⟩) ε) :
    1 ≤ ε := by
  have one : pairs 2 = {(0, 1)} := by decide
  have balanced : Balanced fun u : ZMod 2 × ZMod 2 => u.1 := by unfold Balanced; decide
  simpa [one, balanced.mean_eq_zero, bitSign_add] using mix fun u => u.1

/-- **Inequalities (7.2),** the first with `k² / 2` for the number of pairs. -/
theorem field_inequalities : (k : ℝ) ^ 2 / 2 * (5 / 2 ^ 91) ≤ g / 2 ∧ (g : ℝ) ≤ 1 / 2 ^ 52 / 1024 - 1 / 4 ^ 91 := by
  norm_num [k_eq, g_eq]

/-- A field of `4 ^ 91` elements is large enough: with the PCP that `hasPCP` gives over it, the second system has the properties
of Proposition 7.2 with the error `g / 2`. -/
theorem field_size {F X : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] [AddCommGroup X] [Module F X]
    [Module (ZMod 2) X] [Finite X] [Fintype (Var F X)] {H : Law X} {S : Law (QuadraticConstraint F X)} {satisfiable : Prop}
    (card : Fintype.card F = 4 ^ 91) (pcp : IsPCP (5 / 2 ^ 91) (1 / 2 ^ 52) H S satisfiable)
    {τ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] F} (embeds : Function.Injective τ) :
    Encodes (g / 2) (scatter (cube τ H) (firstSystem S)) satisfiable :=
  secondSystem_encodes pcp embeds (by norm_num [card]) (by norm_num) (by norm_num) field_inequalities.1

end MinimumBisection.Sanity
