import CircularFlows.Rounding

/-! # Finding a subgraph of large strength, and contracting it -/

noncomputable section

namespace CircularFlows.Multigraph
open CircularFlows Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Multigraph V E) {t : ℝ} {S : Finset V}

/-- The edges of the subgraph induced on `S`, without the loops. -/
def inner (S : Finset V) : Finset E := {e | G.tail e ∈ S ∧ G.head e ∈ S ∧ G.tail e ≠ G.head e}

@[simp] theorem mem_inner {e : E} : e ∈ G.inner S ↔ G.tail e ∈ S ∧ G.head e ∈ S ∧ G.tail e ≠ G.head e := by simp [inner]

/-- The subgraph induced on `S` has an edge, and at least as many edges as `t` spanning trees. -/
def IsDenseOn (t : ℝ) (S : Finset V) : Prop := (G.inner S).Nonempty ∧ t * (#S - 1) ≤ #(G.inner S)

/-- The subgraph induced on `S` has strength at least `t`. -/
def IsStrongOn (t : ℝ) (S : Finset V) : Prop :=
  ∀ (k : ℕ) (P : V → Fin k), t * (#(S.image P) - 1) ≤ #{e ∈ G.inner S | P (G.tail e) ≠ P (G.head e)}

variable {G} [Fintype V]

/-- If every vertex has degree 0 or λ, those of degree λ span λ/2 edges each. -/
theorem exists_isDenseOn {l : ℕ} (edge : (G.crossing id).Nonempty) (regular : ∀ v, (G.cut {v}).Nonempty → #(G.cut {v}) = l)
    (ratio : ∀ S : Finset V, t * (#S - 1) ≤ l * #S / 2) : ∃ S, G.IsDenseOn t S := by
  let S : Finset V := {v | (G.cut {v}).Nonempty}
  have edges : G.inner S = G.crossing id := by
    ext e
    simp only [mem_inner, mem_crossing, S, mem_filter, mem_univ, true_and, id]
    exact ⟨fun h => h.2.2, fun ne => ⟨⟨e, by simp [ne.symm]⟩, ⟨e, by simp [ne]⟩, ne⟩⟩
  have degree (v) : (#(G.cut {v}) : ℝ) = if v ∈ S then (l : ℝ) else 0 := by
    split_ifs with h
    · rw [regular v (mem_filter.1 h).2]
    · simpa [S] using h
  have handshake : (#S * l : ℝ) = 2 * #(G.crossing id) := by
    simpa [filter_eq', degree] using G.sum_cut_parts id fun _ => 1
  exact ⟨S, edges ▸ edge, by rw [edges]; linarith [ratio S]⟩

/-- **A smallest dense set has large strength,** because the parts of any partition are too sparse to hold many of its edges. -/
theorem IsDenseOn.exists_isStrongOn (dense : G.IsDenseOn t S) (nonneg : 0 ≤ t) :
    ∃ S, (G.inner S).Nonempty ∧ G.IsStrongOn t S := by
  classical
  obtain ⟨S, dense, smallest⟩ := Set.exists_min_image {S | G.IsDenseOn t S} card (Set.toFinite _) ⟨S, dense⟩
  refine ⟨S, dense.1, fun k P => ?_⟩
  obtain one | two := le_or_gt #(S.image P) 1
  · exact (mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.2 (by exact_mod_cast one))).trans (Nat.cast_nonneg _)
  let part (i : Fin k) : Finset V := {v ∈ S | P v = i}
  have sparse (i) (hi : i ∈ S.image P) : #(G.inner (part i)) ≤ t * (#(part i) - 1) := by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
    obtain ⟨_, hj, ne⟩ := exists_mem_ne two (P u)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
    obtain empty | edge := (G.inner (part (P u))).eq_empty_or_nonempty
    · have : 0 < #(part (P u)) := card_pos.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩
      rw [empty, card_empty, Nat.cast_zero]
      exact mul_nonneg nonneg (sub_nonneg.2 (by exact_mod_cast this))
    · exact le_of_not_ge fun h => (smallest _ ⟨edge, h⟩).not_gt (card_lt_card (filter_ssubset.2 ⟨v, hv, ne⟩))
  have inside : #{e ∈ G.inner S | P (G.tail e) = P (G.head e)} ≤ ∑ i ∈ S.image P, #(G.inner (part i)) := by
    refine (card_le_card fun e he => mem_biUnion.2 ⟨P (G.head e), ?_⟩).trans card_biUnion_le
    rw [mem_filter, mem_inner] at he
    exact ⟨mem_image_of_mem _ he.1.2.1, by simp [part, he]⟩
  have total := card_filter_add_card_filter_not (s := G.inner S) fun e => P (G.tail e) = P (G.head e)
  have few := sum_le_sum sparse
  rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← card_eq_sum_card_image, sum_const, nsmul_one] at few
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add] at total
  linarith [dense.2, (Nat.cast_le (α := ℝ)).2 inside]

/-- The graph with `S` contracted to the vertex `v₀`. The other vertices of `S` remain, without edges. -/
abbrev contract (G : Multigraph V E) (S : Finset V) (v₀ : V) : Multigraph V E :=
  G.identify fun v => if v ∈ S then v₀ else v

/-- Every cut of a contraction is a cut of the graph. -/
theorem IsOddEdgeConnected.identify {l : ℕ} (h : G.IsOddEdgeConnected l) (π : V → V) :
    (G.identify π).IsOddEdgeConnected l := fun X => by
  rw [show (G.identify π).cut X = G.cut {v | π v ∈ X} by ext; simp]
  exact h _

omit [Fintype V] in
theorem crossing_contract_ssubset {a : E} (ha : a ∈ G.inner S) (v₀ : V) : (G.contract S v₀).crossing id ⊂ G.crossing id := by
  rw [mem_inner] at ha
  refine (ssubset_iff_of_subset fun e he => ?_).2 ⟨a, by simp [ha], by simp [ha]⟩
  rw [mem_crossing] at he ⊢
  exact fun (same : G.tail e = G.head e) => he (by simp [same])

/-- **A subgraph of strength `t` can absorb any outflows,** so a circular 2t / (t - 1)-flow extends over it. -/
theorem IsStrongOn.hasCircularFlow (strong : G.IsStrongOn t S) (one : 1 < t) {v₀ : V} (mem : v₀ ∈ S)
    (flow : (G.contract S v₀).HasCircularFlow (2 * t / (t - 1))) : G.HasCircularFlow (2 * t / (t - 1)) := by
  classical
  rw [hasCircularFlow_iff _ (two_le_flowBound one), flowBound_interval one] at flow ⊢
  generalize 1 / (2 * t / (t - 1)) = a at flow ⊢
  obtain ⟨h, within, integral⟩ := flow
  have pos : 0 < t := by linarith
  -- Apply Theorem 3.1 on `S`. The rest of the graph is folded onto `v₀`, and held fixed by intervals of length 0.
  let ρ (v : V) : S := if h : v ∈ S then ⟨v, h⟩ else ⟨v₀, mem⟩
  have : Nonempty S := ⟨ρ v₀⟩
  have partitions : (G.identify ρ).PartitionInequalities fun e => if e ∈ G.inner S then 1 / t else 0 := by
    refine (partitionInequalities_iff _).2 fun k P onto => ?_
    have all : S.image (fun v => P (ρ v)) = univ :=
      eq_univ_of_forall (onto.forall.2 fun v => mem_image.2 ⟨v, v.2, by simp [ρ]⟩)
    have edges : (G.identify ρ).crossing P ∩ G.inner S = {e ∈ G.inner S | P (ρ (G.tail e)) ≠ P (ρ (G.head e))} := by
      ext e; rw [mem_inter, mem_filter, mem_crossing, and_comm]; rfl
    have := strong k fun v => P (ρ v)
    rw [all, card_fin] at this
    rwa [sum_ite_mem, edges, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀' pos]
  obtain ⟨h', within', integral'⟩ := partitions.exists_boundary (fun e => by split_ifs; exacts [by positivity, le_rfl])
    (fun e => if e ∈ G.inner S then a else h e) (fun _ => 0) sum_const_zero
  have fixed (e) (he : e ∉ G.inner S) : h' e = h e := by
    have := within' e
    simp only [he, ite_false, add_zero] at this
    exact this.2.antisymm this.1
  refine ⟨h', fun e => ?_, modEq_of_sum_eq (by simp) v₀ fun v ne => ?_⟩
  · by_cases he : e ∈ G.inner S
    · simpa only [he, ite_true] using within' e
    · exact fixed e he ▸ within e
  by_cases hv : v ∈ S
  · -- Inside `S`, the boundary is integral by the choice of `h'`.
    have fiber : ({w | ρ w = ⟨v, hv⟩} : Finset V) = {v} := by
      ext w
      by_cases hw : w ∈ S
      exacts [by simp [ρ, hw], by simp [ρ, hw, ne.symm, (ne_of_mem_of_not_mem hv hw).symm]]
    simpa only [boundary_identify, fiber, sum_singleton] using integral' ⟨v, hv⟩
  · -- Outside `S`, nothing has changed.
    have fiber : ({w | (if w ∈ S then v₀ else w) = v} : Finset V) = {v} := by
      ext w
      by_cases hw : w ∈ S
      exacts [by simp [hw, ne.symm, ne_of_mem_of_not_mem hw hv], by simp [hw]]
    have same : G.boundary h' v = G.boundary h v := by
      simp only [boundary_eq]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ G.inner S
      · rw [mem_inner] at he
        simp [ne_of_mem_of_not_mem he.1 hv, ne_of_mem_of_not_mem he.2.1 hv]
      · rw [fixed e he]
    simpa only [boundary_identify, fiber, sum_singleton, same] using integral v

end CircularFlows.Multigraph
