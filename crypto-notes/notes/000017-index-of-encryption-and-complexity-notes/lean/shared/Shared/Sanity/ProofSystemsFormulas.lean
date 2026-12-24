import Mathlib
import Shared.Algebra.Graphs.Multigraph
import Shared.ProofSystems.Communication.Rectangles
import Shared.ProofSystems.Consistency
import Shared.ProofSystems.Expansion.Basic
import Shared.ProofSystems.RandomCNF.Unsatisfiable
import Shared.ProofSystems.Tseitin.Basic

/-!
# Tests of the formulas that are refuted, and of protocols

This file tests `CNF.size`, `CNF.Expands`, `CNF.BoundaryExpands`, `RandomCNF.prob`, `Tseitin.formula`, `CNF.Consistent` and
`Communication.Protocol`. It compares expansion with that of bipartite graphs, says when a Tseitin formula is satisfiable, and gives
the values in small and in degenerate cases.
-/

namespace ProofSystems.Sanity.ProofSystemsFormulas

/-! ## Size -/

/-- The size of a CNF counts literals, so empty clauses are free. -/
theorem size_example : CNF.size [[(0, true), (1, false)], [], [(0, true), (0, true)]] = 4 := rfl

/-- `size` counts literals only. It bounds the number of clauses when no clause is empty. -/
theorem length_le_size {V : Type} {Φ : CNF V} (h : [] ∉ Φ) : Φ.length ≤ Φ.size := by
  induction Φ with
  | nil => simp
  | cons C Φ ih =>
    have hC : 0 < C.length := List.length_pos_iff.2 fun e => h (by simp [e])
    have := ih fun e => h (by simp [e])
    simp only [CNF.size, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-! ## Expansion -/

section
variable {V : Type} [DecidableEq V]

private theorem sublist_iff (Φ R : CNF V) : R.Sublist Φ ↔
    ∃ S : Finset (Fin Φ.length), R = (S.sort (· ≤ ·)).map Φ.get := by
  constructor
  · intro h
    obtain ⟨is, rfl, sorted⟩ := List.sublist_eq_map_getElem h
    refine ⟨is.toFinset, ?_⟩
    rw [(List.toFinset_sort (· ≤ ·) (sorted.imp ne_of_lt)).2 (sorted.imp le_of_lt)]
    rfl
  · rintro ⟨S, rfl⟩
    have : (S.sort (· ≤ ·)).Sublist (List.finRange Φ.length) :=
      List.sublist_of_subperm_of_pairwise ((S.sort_nodup _).subperm fun _ _ => List.mem_finRange _) (S.pairwise_sort _)
        ((List.pairwise_lt_finRange _).imp le_of_lt)
    simpa using this.map Φ.get

/-- **The two kinds of expansion of a CNF are those of the bipartite graph between its clauses and its variables.** -/
theorem expands_iff (Φ : CNF V) (r c : ℝ) :
    (Φ.Expands r c ↔ Bipartite.IsExpander (fun i => Clause.vars (Φ.get i)) r c) ∧
    (Φ.BoundaryExpands r c ↔ Bipartite.IsBoundaryExpander (fun i => Clause.vars (Φ.get i)) r c) := by
  have vars (S : Finset (Fin Φ.length)) : CNF.vars ((S.sort (· ≤ ·)).map Φ.get) =
      Bipartite.neighbors (fun i => Clause.vars (Φ.get i)) S := by
    ext v; simp only [CNF.mem_vars, Bipartite.mem_neighbors, List.mem_map, Finset.mem_sort, exists_exists_and_eq_and]
  have boundary (S : Finset (Fin Φ.length)) : CNF.boundary ((S.sort (· ≤ ·)).map Φ.get) =
      Bipartite.uniqueNeighbors (fun i => Clause.vars (Φ.get i)) S := by
    ext v
    rw [CNF.mem_boundary, Bipartite.mem_uniqueNeighbors_iff_card, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((S.sort_nodup _).filter _)]
    congr! 2
    ext i; simp
  simp only [CNF.Expands, CNF.BoundaryExpands, Bipartite.IsExpander, Bipartite.IsBoundaryExpander, sublist_iff,
    forall_exists_index, forall_eq_apply_imp_iff, vars, boundary, List.length_map, Finset.length_sort, and_self]

/-- A repeated clause has no boundary. -/
theorem not_boundaryExpands_of_repeated (C : Clause V) {c : ℝ} (hc : 0 < c) : ¬CNF.BoundaryExpands [C, C] 2 c := fun h => by
  have empty : CNF.boundary [C, C] = ∅ := by
    ext v; by_cases hv : v ∈ C.vars <;> simp [CNF.mem_boundary, hv]
  have := h _ (.refl _) (by simp)
  simp only [empty, Finset.card_empty, List.length_cons, List.length_nil] at this
  norm_num at this
  linarith

end

/-- One clause with two variables expands by a factor 2. Two copies of it do not, and have no boundary. -/
theorem expansion_example :
    let C : Clause (Fin 2) := [(0, true), (1, false)]
    CNF.Expands [C] 2 2 ∧ CNF.BoundaryExpands [C] 2 2 ∧ ¬CNF.Expands [C, C] 2 2 ∧ CNF.boundary [C, C] = ∅ := by
  intro C
  have boundary : CNF.BoundaryExpands [C] 2 2 := fun R hR _ => by
    rcases List.sublist_singleton.1 hR with rfl | rfl
    · simp
    · rw [show (CNF.boundary [C]).card = 2 by decide]; simp
  refine ⟨boundary.expands, boundary, fun h => ?_, by decide⟩
  have := h [C, C] (List.Sublist.refl _) (by simp)
  rw [show (CNF.vars [C, C]).card = 2 by decide] at this
  norm_num at this

/-! ## Random CNFs -/

section
open RandomCNF

/-- If `k > n` there is no clause to draw, and with at least one clause every probability is 0. So an upper bound on a
probability has content only for `k ≤ n`. -/
theorem prob_eq_zero_of_lt {n k m : ℕ} (h : n < k) (P : CNF (Fin n) → Prop) : prob n k (m + 1) P = 0 :=
  prob_eq_zero fun ω => absurd (Fintype.card_le_of_injective _ (ω 0).2) (by simpa using h)

/-- Two random unit clauses on one variable contradict each other half of the time. -/
theorem prob_two_unit_clauses : prob 1 1 2 (fun Φ => ¬Φ.Satisfiable) = 1 / 2 := by
  have union := @prob_or_add_prob_and 1 1 2 (·.Holds fun _ => true) (·.Holds fun _ => false)
  have never : prob 1 1 2 (fun Φ => Φ.Holds (fun _ => true) ∧ Φ.Holds fun _ => false) = 0 := prob_eq_zero fun ω ⟨a, b⟩ => by
    have mem := Sample.mem_toCNF.2 ⟨0, (rfl : List.ofFn (ω 0).1 = _)⟩
    obtain ⟨l, hl, a⟩ := a _ mem
    obtain ⟨l', hl', b⟩ := b _ mem
    simp only [List.ofFn_succ, List.ofFn_zero, List.mem_singleton] at hl hl'
    exact absurd (a.trans (hl.trans hl'.symm ▸ b.symm)) (by simp)
  have either : prob 1 1 2 CNF.Satisfiable = prob 1 1 2 fun Φ => Φ.Holds (fun _ => true) ∨ Φ.Holds fun _ => false :=
    prob_congr fun ω => ⟨fun ⟨x, hx⟩ => by
      obtain ⟨b, rfl⟩ : ∃ b, x = fun _ => b := ⟨x 0, funext fun i => congrArg x (Subsingleton.elim _ _)⟩
      cases b <;> simp [hx], fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩
  rw [never, prob_holds le_rfl, prob_holds le_rfl] at union
  rw [prob_not le_rfl, either]
  linarith

end

/-! ## Tseitin formulas -/

/-- **On a connected graph, a Tseitin formula is satisfiable exactly if the total charge is even.** -/
theorem tseitin_satisfiable_iff {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}
    (connected : G.toSimpleGraph.Preconnected) (charge : V → ZMod 2) :
    (Tseitin.formula G charge).Satisfiable ↔ ∑ u, charge u = 0 := by
  classical
  have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨fun h => by_contra fun odd => Tseitin.not_satisfiable (two _ odd) h, fun even => ?_⟩
  let boundary : (E → ZMod 2) →ₗ[ZMod 2] V → ZMod 2 :=
    { toFun := fun y u => ∑ e ∈ G.cut {u}, y e
      map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ => by simp [Finset.mul_sum] }
  have pairs {u v : V} (h : G.toSimpleGraph.Reachable u v) : Pi.single u 1 - Pi.single v 1 ∈ LinearMap.range boundary := by
    refine (Submodule.Quotient.eq _).1 (G.apply_eq_of_reachable
      (f := fun w => (LinearMap.range boundary).mkQ (Pi.single w 1)) (fun e => (Submodule.Quotient.eq _).2
        ⟨Pi.single e 1, funext fun w => ?_⟩) h)
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_pi_single', Tseitin.mem_cut_singleton, Pi.sub_apply,
      Pi.single_apply]
    simp only [eq_comm (a := w)]
    by_cases a : G.tail e = w <;> by_cases b : G.head e = w <;> simp [a, b]
  obtain ⟨y, hy⟩ : charge ∈ LinearMap.range boundary := by
    cases isEmpty_or_nonempty V with
    | inl _ => exact ⟨0, Subsingleton.elim _ _⟩
    | inr h =>
      obtain ⟨root⟩ := h
      have : charge = ∑ u, charge u • (Pi.single u 1 - Pi.single root 1 : V → ZMod 2) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, even, zero_smul, sub_zero]
        ext w; simp [Pi.single_apply]
      exact this ▸ Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (pairs (connected u root))
  refine ⟨fun e => y e = 1, Tseitin.holds_formula.2 fun u => ?_⟩
  rw [Tseitin.HoldsAt, ← hy, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : y e = 0
  · simp [h]
  · simp [two _ h]

/-! ## Local consistency -/

/-- The contradiction `x ∧ ¬x` survives an examiner without memory, and not one who remembers an answer. -/
theorem consistent_example : CNF.Consistent [[((), true)], [((), false)]] 0 ∧ ¬CNF.Consistent [[((), true)], [((), false)]] 1 := by
  refine ⟨⟨(· = []), rfl, by simp, fun _ _ h s => List.subset_nil.1 (h ▸ s), by simp, by
    simp [PartialAssignment.Falsifies]⟩, fun ⟨H, h⟩ => ?_⟩
  obtain ⟨b, hb⟩ := h.extend [] h.empty Nat.one_pos ()
  exact h.safe _ hb [((), !b)] (by cases b <;> simp) (by simp [PartialAssignment.Falsifies])

/-! ## Communication -/

section
open Communication Communication.Protocol
variable {X Y Z : Type}

/-- Branches that no input reaches do not matter: if at most `c` bits are sent on every input, then a protocol of height at most
`c` gives the same outputs. With `transcript_length_le`, the least cost is the least number of bits in the worst case. -/
theorem exists_cost_le (P : Protocol X Y Z) (c : ℕ) :
    ∃ Q : Protocol X Y Z, Q.cost ≤ c ∧ ∀ x y, (P.transcript x y).length ≤ c → Q.run x y = P.run x y := by
  induction P generalizing c with
  | output z => exact ⟨output z, Nat.zero_le _, fun _ _ _ => rfl⟩
  | alice bit next ih =>
    cases c with
    | zero => exact (ih true 0).imp fun _ h => ⟨h.1, fun x y h => by simp [transcript] at h⟩
    | succ c =>
      choose Q cost run using (ih · c)
      exact ⟨alice bit Q, Nat.succ_le_succ (Nat.max_le.2 ⟨cost _, cost _⟩), fun x y h => run _ x y (by simpa [transcript] using h)⟩
  | bob bit next ih =>
    cases c with
    | zero => exact (ih true 0).imp fun _ h => ⟨h.1, fun x y h => by simp [transcript] at h⟩
    | succ c =>
      choose Q cost run using (ih · c)
      exact ⟨bob bit Q, Nat.succ_le_succ (Nat.max_le.2 ⟨cost _, cost _⟩), fun x y h => run _ x y (by simpa [transcript] using h)⟩

/-- Both parties learn the output, so even a bit that Alice holds costs one bit. -/
theorem output_is_public {P : Protocol Bool Unit Bool} (h : P.Computes fun x _ => x) : 1 ≤ P.cost := by
  cases P with
  | output z => exact absurd ((h true ()).symm.trans (h false ())) (by simp)
  | _ => exact Nat.le_add_left _ _

/-- Without possible outputs there is no protocol, so bounds for all protocols need an inhabited set of outputs. -/
theorem protocol_nonempty_iff : Nonempty (Protocol X Y Z) ↔ Nonempty Z := by
  refine ⟨fun ⟨P⟩ => ?_, fun ⟨z⟩ => ⟨output z⟩⟩
  induction P with
  | output z => exact ⟨z⟩
  | alice _ _ ih | bob _ _ ih => exact ih true

end

end ProofSystems.Sanity.ProofSystemsFormulas
