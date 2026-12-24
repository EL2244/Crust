import CircularFlows.Definitions
import Shared.Algebra.Graphs.Multigraph

/-! # Rules for boundaries and cuts -/

namespace CircularFlows.Multigraph
open CircularFlows Finset

variable {V W E K : Type} (G : Multigraph V E)

/-- The graph in which vertices with the same image under `π` are identified. Edges between them become loops. -/
def identify (π : V → W) : Multigraph W E := ⟨fun e => π (G.tail e), fun e => π (G.head e)⟩

@[simp] theorem identify_tail (π : V → W) (e : E) : (G.identify π).tail e = π (G.tail e) := rfl

@[simp] theorem identify_head (π : V → W) (e : E) : (G.identify π).head e = π (G.head e) := rfl

variable [Fintype E]

section Group
variable [AddCommGroup K] (f g : E → K) (v : V)

theorem boundary_eq [DecidableEq V] :
    G.boundary f v = ∑ e, ((if G.tail e = v then f e else 0) - if G.head e = v then f e else 0) := by
  simp only [boundary, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> rfl

theorem boundary_add : G.boundary (fun e => f e + g e) v = G.boundary f v + G.boundary g v := by
  simp only [boundary, sum_add_distrib, add_sub_add_comm]

theorem boundary_sub : G.boundary (fun e => f e - g e) v = G.boundary f v - G.boundary g v := by
  simp only [boundary, sum_sub_distrib]
  exact sub_sub_sub_comm ..

/-- The edges inside `S` cancel in the total boundary of `S`. -/
theorem sum_boundary [DecidableEq V] (S : Finset V) :
    ∑ v ∈ S, G.boundary f v = ∑ e, ((if G.tail e ∈ S then f e else 0) - if G.head e ∈ S then f e else 0) := by
  simp only [boundary_eq]
  rw [sum_comm]
  simp [sum_sub_distrib]

@[simp] theorem sum_boundary_univ [Fintype V] : ∑ v, G.boundary f v = 0 := by
  classical
  simp [sum_boundary]

theorem boundary_identify [Fintype V] [DecidableEq W] (π : V → W) (w : W) :
    (G.identify π).boundary f w = ∑ v with π v = w, G.boundary f v := by
  classical
  rw [sum_boundary, boundary_eq]
  simp only [mem_filter, mem_univ, true_and]
  rfl

end Group

section Ring
variable [CommRing K]

theorem boundary_const_mul (c : K) (f : E → K) (v : V) : G.boundary (fun e => c * f e) v = c * G.boundary f v := by
  simp only [boundary, mul_sub, mul_sum]

theorem boundary_intCast (f : E → ℤ) (v : V) : G.boundary (fun e => (f e : K)) v = (G.boundary f v : ℤ) := by
  simp [boundary]

/-- Summation by parts. -/
theorem sum_mul_boundary [Fintype V] (x : V → K) (f : E → K) :
    ∑ v, x v * G.boundary f v = ∑ e, (x (G.tail e) - x (G.head e)) * f e := by
  classical
  simp only [boundary_eq, mul_sum]
  rw [sum_comm]
  simp [mul_sub, sub_mul, sum_sub_distrib]

end Ring

/-- No more can flow out of a set than its cut carries. -/
theorem sum_boundary_le [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {f c : E → K} (h : ∀ e, |f e| ≤ c e)
    (S : Finset V) : ∑ v ∈ S, G.boundary f v ≤ ∑ e ∈ G.cut S, c e := by
  classical
  rw [sum_boundary, Multigraph.cut, sum_filter]
  refine sum_le_sum fun e _ => ?_
  have := abs_le.1 (h e)
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh] <;> linarith [this.1, this.2]

theorem hasCircularFlow_of_loops (loops : ∀ e, G.tail e = G.head e) {r : ℝ} (two : 2 ≤ r) : G.HasCircularFlow r := by
  classical
  exact ⟨two, fun _ => 1, fun v => by simp [boundary_eq, loops], fun _ => by rw [abs_one]; exact ⟨le_rfl, by linarith⟩⟩

variable {G} {l l' : ℕ} {r r' : ℝ}

theorem IsEdgeConnected.mono (h : G.IsEdgeConnected l) (le : l' ≤ l) : G.IsEdgeConnected l' :=
  fun S u hu v hv => le.trans (h S u hu v hv)

theorem IsOddEdgeConnected.mono (h : G.IsOddEdgeConnected l) (le : l' ≤ l) : G.IsOddEdgeConnected l' :=
  fun S odd => le.trans (h S odd)

theorem IsEdgeConnected.isOddEdgeConnected (h : G.IsEdgeConnected l) : G.IsOddEdgeConnected l := by
  intro S odd
  obtain ⟨e, he⟩ := card_pos.1 odd.pos
  rw [G.mem_cut] at he
  by_cases ht : G.tail e ∈ S
  · exact h S _ ht _ (he.1 ht)
  · exact h S (G.head e) (by tauto) _ ht

/-- An even edge-connectivity can be rounded up for the odd cuts. -/
theorem IsEdgeConnected.isOddEdgeConnected_succ (h : G.IsEdgeConnected l) (even : Even l) :
    G.IsOddEdgeConnected (l + 1) :=
  fun S odd => (h.isOddEdgeConnected S odd).lt_of_ne fun eq => Nat.not_even_iff_odd.2 odd (eq ▸ even)

theorem HasCircularFlow.mono (h : G.HasCircularFlow r) (le : r ≤ r') : G.HasCircularFlow r' :=
  let ⟨two, f, flow, bounds⟩ := h
  ⟨two.trans le, f, flow, fun e => ⟨(bounds e).1, (bounds e).2.trans (by linarith)⟩⟩

theorem FlowNumberBelow.hasCircularFlow (h : G.FlowNumberBelow r) (le : r ≤ r') : G.HasCircularFlow r' :=
  let ⟨_, lt, flow⟩ := h
  flow.mono (lt.le.trans le)

end CircularFlows.Multigraph
