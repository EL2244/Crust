import CircularFlows.Graphs.Boundary

/-! # An orientation is a current of one unit on every edge -/

namespace CircularFlows.Multigraph
open CircularFlows Finset

variable {V E K : Type} (G : Multigraph V E) {D : Multigraph V E} (p : E → Prop) [DecidablePred p]

/-- The orientation that reverses the edges with the property `p`. -/
def reverse : Multigraph V E where
  tail e := if p e then G.head e else G.tail e
  head e := if p e then G.tail e else G.head e

theorem reverse_isOrientationOf : (G.reverse p).IsOrientationOf G := fun e =>
  Sym2.eq_iff.2 (by by_cases h : p e <;> simp [reverse, h])

variable {G} in
theorem IsOrientationOf.eq_reverse [DecidableEq V] (h : D.IsOrientationOf G) :
    D = G.reverse fun e => D.tail e ≠ G.tail e := by
  ext e <;> have := Sym2.eq_iff.1 (h e) <;> simp only [reverse] <;> grind

variable [Fintype E]

@[simp] theorem cut_reverse (S : Finset V) : (G.reverse p).cut S = G.cut S := by
  ext e
  simp only [Multigraph.mem_cut, reverse]
  split_ifs <;> tauto

theorem boundary_reverse [AddCommGroup K] (f : E → K) (v : V) :
    (G.reverse p).boundary f v = G.boundary (fun e => if p e then -f e else f e) v := by
  classical
  simp only [boundary_eq]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : p e <;> by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;> simp [reverse, h, ht, hh]

theorem outDegree_eq [DecidableEq V] (v : V) : (G.outDegree v : ℤ) = ∑ e, if G.tail e = v then 1 else 0 := by
  simp only [outDegree, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> rfl

theorem sum_outDegree [DecidableEq V] (S : Finset V) :
    ∑ v ∈ S, (G.outDegree v : ℤ) = ∑ e, if G.tail e ∈ S then 1 else 0 := by
  simp only [outDegree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem sum_outDegree_univ [Fintype V] : ∑ v, (G.outDegree v : ℤ) = Fintype.card E := by
  classical
  simp [sum_outDegree]

theorem outDegree_sub_inDegree (v : V) : (G.outDegree v - G.inDegree v : ℤ) = G.boundary (fun _ => 1) v := by
  simp [outDegree, inDegree, boundary]

variable {G} in
theorem IsOrientationOf.outDegree_add_inDegree (h : D.IsOrientationOf G) (v : V) :
    D.outDegree v + D.inDegree v = G.degree v := by
  simp only [outDegree, inDegree, Multigraph.degree, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨tail, head⟩ | ⟨tail, head⟩ := Sym2.eq_iff.1 (h e)
  · rw [tail, head]
  · rw [tail, head, add_comm]

/-- Reversing a set of edges lowers the out-degrees by its boundary. -/
theorem outDegree_reverse (v : V) :
    ((G.reverse p).outDegree v : ℤ) = G.outDegree v - G.boundary (fun e => if p e then 1 else 0) v := by
  classical
  simp only [outDegree_eq, boundary_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by by_cases h : p e <;> simp [reverse, h]

theorem isBalancedModulo_iff (m : ℕ) : G.IsBalancedModulo m ↔ ∀ v, (m : ℤ) ∣ G.boundary (fun _ => 1) v :=
  forall_congr' fun v => by rw [← outDegree_sub_inDegree, Int.modEq_iff_dvd, dvd_sub_comm]

/-- A modulo `m`-orientation is a current with values ±1 whose net outflows are multiples of `m`. -/
theorem hasModuloOrientation_iff (m : ℕ) :
    G.HasModuloOrientation m ↔ ∃ σ : E → ℤ, (∀ e, σ e = 1 ∨ σ e = -1) ∧ ∀ v, (m : ℤ) ∣ G.boundary σ v := by
  classical
  constructor
  · rintro ⟨D, orients, balanced⟩
    rw [orients.eq_reverse, isBalancedModulo_iff] at balanced
    simp only [boundary_reverse] at balanced
    exact ⟨_, fun e => by split_ifs <;> simp, balanced⟩
  · rintro ⟨σ, unit, dvd⟩
    refine ⟨G.reverse (σ · = -1), G.reverse_isOrientationOf _, (isBalancedModulo_iff _ _).2 fun v => ?_⟩
    have : (fun e => if σ e = -1 then -1 else 1) = σ := funext fun e => by obtain h | h := unit e <;> simp [h]
    rw [boundary_reverse, this]
    exact dvd v

omit [Fintype E] in
/-- A directed graph is strongly connected if some edge leaves every nonempty proper set of vertices. -/
theorem isStronglyConnected_of_edge_leaves [Fintype V]
    (h : ∀ S : Finset V, ∀ u ∈ S, ∀ v ∉ S, ∃ e, G.tail e ∈ S ∧ G.head e ∉ S) : G.IsStronglyConnected := by
  classical
  intro u v
  by_contra unreachable
  obtain ⟨e, tail, head⟩ := h {w | Relation.ReflTransGen (fun x y => ∃ e, G.tail e = x ∧ G.head e = y) u w}
    u (mem_filter.2 ⟨mem_univ _, .refl⟩) v (by simpa using unreachable)
  exact head (mem_filter.2 ⟨mem_univ _, (mem_filter.1 tail).2.tail ⟨e, rfl, rfl⟩⟩)

end CircularFlows.Multigraph
