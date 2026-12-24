import TractableCSP.LichterPago.Statements
import TractableCSP.LichterPago.LocalDistributions
import Shared.Algebra.Graphs.CubicExpanders

/-!
# Unsolvable systems that look solvable on every k variables (Section 2.1)

The paper cites Feder and Vardi for these systems. We take Tseitin's, on a cubic expander. The variables are the edges, and
the equations ask for a flow modulo p that has a source and no sink, which is impossible. But whichever k edges we look at,
the other edges still connect more than half of the vertices. A sink can be hidden at any of these, and the distribution of a
random flow on the k edges does not show at which.
-/

noncomputable section
namespace TractableCSP.LichterPago
open Finset Classical

variable {p k m n : ℕ}

/-- The system has distributions of partial solutions that fit together. Their denominator is a power of p, and so is
the numerator of every positive probability. -/
def LooksSolvable (k : ℕ) (X : System p n) : Prop :=
  ∃ L : LocalDistributions k (Fin n) (ZMod p), Fintype.card L.Row ∣ p ^ n ∧ (∀ y ∈ L.support, L.count y ∣ p ^ n) ∧
    ∀ U, #U ≤ k → ∀ i, ∀ e ∈ X, (∀ j, e.2 j ∈ U) → Holds e.1 fun j => L.row U i (e.2 j)

/-! ## Flows -/

/-- How much of the flow x leaves each vertex. -/
def outflow (p : ℕ) (G : Multigraph (Fin m) (Fin n)) : (Fin n → ZMod p) →+ Fin m → ZMod p :=
  .mk' (fun x u => ∑ e with G.tail e = u, x e - ∑ e with G.head e = u, x e) fun x y => funext fun u => by
    simp only [Pi.add_apply, sum_add_distrib]
    ring

variable {G : Multigraph (Fin m) (Fin n)} {U W : Finset (Fin n)} {u v v' : Fin m}

theorem outflow_apply (x : Fin n → ZMod p) :
    outflow p G x u = ∑ e with G.tail e = u, x e - ∑ e with G.head e = u, x e := rfl

/-- What leaves one vertex enters another. -/
theorem sum_outflow (x : Fin n → ZMod p) : ∑ u, outflow p G x u = 0 := by
  simp only [outflow_apply, sum_sub_distrib, sum_fiberwise, sub_self]

/-- In a cubic graph, the outflow of a vertex is a linear form in three variables. -/
theorem exists_three_edges (cubic : G.IsRegularOfDegree 3) (u : Fin m) :
    ∃ (sign : Fin 3 → ZMod p) (edge : Fin 3 → Fin n), ∀ x, ∑ j, sign j * x (edge j) = outflow p G x u := by
  have ends : Fin 3 ≃ {e // G.tail e = u} ⊕ {e // G.head e = u} := Fintype.equivOfCardEq <| by
    simp [Fintype.card_subtype, ← G.degree_eq, cubic u]
  refine ⟨fun j => (ends j).elim 1 (-1), fun j => (ends j).elim (↑) (↑), fun x => ?_⟩
  have at_u (side : Fin n → Fin m) : ∑ e with side e = u, x e = ∑ e : {e // side e = u}, x e := sum_subtype _ (by simp) x
  rw [ends.sum_comp fun e => (e.elim 1 (-1) : ZMod p) * x (e.elim (↑) (↑)), outflow_apply, at_u, at_u]
  simp [sub_eq_add_neg]

/-- One unit can flow from u to v without using the edges in U. -/
def Joined (p : ℕ) (G : Multigraph (Fin m) (Fin n)) (U : Finset (Fin n)) (u v : Fin m) : Prop :=
  ∃ x, (∀ e ∈ U, x e = 0) ∧ outflow p G x = Pi.single u 1 - Pi.single v 1

theorem Joined.rfl : Joined p G U u u := ⟨0, by simp, by simp⟩

theorem Joined.symm : Joined p G U u v → Joined p G U v u :=
  fun ⟨x, avoids, flow⟩ => ⟨-x, by simpa using avoids, by simp [flow]⟩

theorem Joined.trans : Joined p G U u v → Joined p G U v v' → Joined p G U u v' :=
  fun ⟨x, avoids, flow⟩ ⟨y, avoids', flow'⟩ => ⟨x + y, fun e he => by simp [avoids e he, avoids' e he], by simp [flow, flow']⟩

theorem Joined.mono (sub : W ⊆ U) : Joined p G U u v → Joined p G W u v :=
  fun ⟨x, avoids, flow⟩ => ⟨x, fun e he => avoids e (sub he), flow⟩

theorem joined_ends {e : Fin n} (unseen : e ∉ U) : Joined p G U (G.tail e) (G.head e) :=
  ⟨Pi.single e 1, fun e' he => Pi.single_eq_of_ne (ne_of_mem_of_not_mem he unseen) _,
    funext fun u => by simp [outflow_apply, Pi.single_apply, eq_comm (a := u)]⟩

/-! ## The giant component -/

/-- The vertices that are joined to u without the edges in U. -/
def component (p : ℕ) (G : Multigraph (Fin m) (Fin n)) (U : Finset (Fin n)) (u : Fin m) : Finset (Fin m) :=
  {v | Joined p G U u v}

@[simp] theorem mem_component : v ∈ component p G U u ↔ Joined p G U u v := by simp [component]

theorem cut_component : G.cut (component p G U u) ⊆ U := fun e crosses => by
  by_contra unseen
  have same_side : Joined p G U u (G.tail e) ↔ Joined p G U u (G.head e) :=
    ⟨(·.trans (joined_ends unseen)), (·.trans (joined_ends unseen).symm)⟩
  simp [same_side] at crosses

/-- In a large expander, deleting k edges leaves a component with more than half of the vertices. -/
theorem exists_giant {h : ℝ} (expander : G.IsEdgeExpander h) (positive : 0 < h) (large : 4 * k < h * m) (size : #U ≤ k) :
    ∃ u, m < 2 * #(component p G U u) := by
  -- A set of at most half of the vertices that U cuts off has at most a quarter of them.
  have quarter {S : Finset (Fin m)} (cut_off : G.cut S ⊆ U) (half : 2 * #S ≤ m) : 4 * #S < m := by
    have expands := expander S (by simpa using half)
    have few : (#(G.cut S) : ℝ) ≤ k := by exact_mod_cast (card_le_card cut_off).trans size
    exact_mod_cast lt_of_mul_lt_mul_left (a := h) (b := 4 * #S) (c := m) (by linarith) positive.le
  -- So if all components were that small, one more could be added to a maximal such set.
  by_contra! small
  obtain ⟨S, ⟨cut_off, half⟩, maximal⟩ :=
    (Set.toFinite {S : Finset (Fin m) | G.cut S ⊆ U ∧ 2 * #S ≤ m}).exists_maximal ⟨∅, fun e => by simp, by simp⟩
  have small_S := quarter cut_off half
  obtain ⟨u, -, new⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by rw [card_fin]; omega)
  have small_component := quarter cut_component (small u)
  have union_le := card_union_le S (component p G U u)
  refine new (maximal (y := S ∪ component p G U u) ⟨fun e crosses => ?_, by omega⟩ subset_union_left
    (mem_union_right _ (mem_component.2 .rfl)))
  refine union_subset cut_off (cut_component (p := p) (G := G) (u := u)) ?_
  simp only [Multigraph.mem_cut, mem_union] at crosses ⊢
  tauto

/-- There is only one giant component. -/
theorem joined_of_giant (sub : W ⊆ U) (hu : m < 2 * #(component p G U u)) (hv : m < 2 * #(component p G W v)) :
    Joined p G W u v := by
  obtain ⟨x, both⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ (component p G U u))
    (subset_univ (component p G W v)) (by rw [card_fin]; omega)
  rw [mem_inter, mem_component, mem_component] at both
  exact (both.1.mono sub).trans both.2.symm

/-! ## The system -/

/-- The flows from one source to a sink that is hidden from U. As U varies, their uniform distributions fit together. -/
theorem exists_hidden_sink [NeZero p] (sink : Finset (Fin n) → Fin m)
    (giant : ∀ U, #U ≤ k → m < 2 * #(component p G U (sink U))) :
    ∃ L : LocalDistributions k (Fin n) (ZMod p), Fintype.card L.Row ∣ p ^ n ∧ (∀ y ∈ L.support, L.count y ∣ p ^ n) ∧
      ∀ U, #U ≤ k → ∀ i, outflow p G (L.row U i) = Pi.single (sink ∅) 1 - Pi.single (sink U) 1 := by
  have reached (U : Finset (Fin n)) : ∃ x, #U ≤ k → outflow p G x = Pi.single (sink ∅) 1 - Pi.single (sink U) 1 := by
    by_cases size : #U ≤ k
    · exact (joined_of_giant (empty_subset U) (giant U size) (giant ∅ (by simp))).symm.imp fun _ h _ => h.2
    · exact ⟨0, fun h => (size h).elim⟩
  choose base flow using reached
  -- The rows are one such flow plus each circulation.
  let circulations := (outflow p G).ker
  refine ⟨⟨circulations, fun U c => base U + c, fun {W U} sub size => ?fit⟩, ?denominator, ?numerator, fun U size c => ?flows⟩
  case fit =>
    -- Moving the sink along edges outside W only shifts the circulation.
    have size' := (card_le_card sub).trans size
    obtain ⟨x, avoids, moves⟩ := joined_of_giant sub (giant U size) (giant W size')
    have shift : base W - base U - x ∈ circulations := by simp [circulations, flow U size, flow W size', moves]
    refine ⟨Equiv.addLeft ⟨_, shift⟩, fun c e he => ?_⟩
    show base U e + (base W e - base U e - x e + c.1 e) = base W e + c.1 e
    linear_combination -avoids e he
  case denominator => simpa using circulations.card_addSubgroup_dvd_card
  case numerator =>
    -- The rows that contain y are a coset of the circulations that vanish on its variables.
    intro y ⟨_, (c₀ : circulations), (contains : Contains (base (vars y) + c₀.1) y)⟩
    let hidden : AddSubgroup circulations :=
      ((AddMonoidHom.pi fun e : vars y => Pi.evalAddMonoidHom _ e.1).comp circulations.subtype).ker
    have coset (c : circulations) : Contains (base (vars y) + (c + c₀).1) y ↔ c ∈ hidden := by
      simp only [hidden, AddMonoidHom.mem_ker, funext_iff, Subtype.forall]
      exact forall₂_congr fun e he => by simp [contains e he]
    have count : (∑ c : circulations, if Contains (base (vars y) + c.1) y then 1 else 0 : ℤ) = Nat.card hidden := by
      rw [← Equiv.sum_comp (Equiv.addRight c₀)]
      simp only [Equiv.coe_addRight, coset]
      rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine count.dvd.trans (Int.natCast_dvd_natCast.2 (hidden.card_addSubgroup_dvd_card.trans ?_) |>.trans (Nat.cast_pow p n).dvd)
    simpa using circulations.card_addSubgroup_dvd_card
  case flows => simp [flow U size, show outflow p G c.1 = 0 from c.2]

/-- **At every level there is an unsolvable system modulo p that looks solvable.** -/
theorem exists_deceptive_system (p k : ℕ) [Fact p.Prime] : ∃ (n : ℕ) (X : System p n), ¬ Solvable X ∧ LooksSolvable k X := by
  obtain ⟨m, n, G, h, cubic, expander, positive, large, two⟩ : ∃ (m n : ℕ) (G : Multigraph (Fin m) (Fin n)) (h : ℝ),
      G.IsRegularOfDegree 3 ∧ G.IsEdgeExpander h ∧ 0 < h ∧ 4 * k < h * m ∧ 2 ≤ m := by
    obtain ⟨c, hc, γ, hγ, family⟩ := Multigraph.exists_cubic_expanders
    obtain ⟨N, large⟩ := exists_nat_gt (4 * k / (γ / 2))
    obtain ⟨G, -, cubic, -, expander⟩ := family (N + 1)
    have enough := Nat.le_mul_of_pos_left (N + 1) hc
    exact ⟨_, _, G, _, cubic, expander, half_pos hγ,
      (div_lt_iff₀' (half_pos hγ)).1 (large.trans_le (Nat.cast_le.2 (by omega))), by omega⟩
  have hidden (U : Finset (Fin n)) : ∃ u, #U ≤ k → m < 2 * #(component p G U u) :=
    if size : #U ≤ k then (exists_giant expander positive large size).imp fun _ h _ => h
    else ⟨⟨0, by omega⟩, fun h => (size h).elim⟩
  choose sink giant using hidden
  choose sign edge form using exists_three_edges (p := p) cubic
  -- One unit is to leave the source, and nothing is to leave any other vertex.
  let supply : Fin m → ZMod p := Pi.single (sink ∅) 1
  refine ⟨n, List.ofFn fun u => ((sign u, supply u), edge u), ?_, ?_⟩
  · intro ⟨x, solves⟩
    have flow : ∀ u, outflow p G x u = supply u := by simpa only [List.forall_mem_ofFn_iff, Holds, form] using solves
    simpa [flow, supply, Pi.single_apply] using sum_outflow (G := G) x
  · obtain ⟨L, denominator, numerator, flow⟩ := exists_hidden_sink sink giant
    refine ⟨L, denominator, numerator, fun U size i => List.forall_mem_ofFn_iff.2 fun u seen => ?_⟩
    -- The sink is joined to another vertex, so U does not contain all its edges.
    have not_sink : u ≠ sink U := by
      rintro rfl
      obtain ⟨v, joined, other⟩ := exists_mem_ne (s := component p G U (sink U)) (by have := giant U size; omega) (sink U)
      obtain ⟨x, avoids, moves⟩ := mem_component.1 joined
      simpa [moves, other.symm, avoids _ (seen _)] using form (sink U) x
    simp [Holds, form, flow U size, supply, not_sink]

end TractableCSP.LichterPago
