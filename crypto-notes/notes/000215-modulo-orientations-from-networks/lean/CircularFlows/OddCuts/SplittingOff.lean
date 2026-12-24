import CircularFlows.Graphs.Orientations
import CircularFlows.Graphs.Strength

/-! # Zhang's splitting lemma (Lemma 5.1)

We first direct all the edges at the vertex `v` away from it. -/

namespace CircularFlows.Multigraph
open CircularFlows Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Multigraph V E) {l : ℕ}

/-! ## Tight sets -/

/-- Modulo 2, the size of a cut is additive under symmetric difference. -/
theorem cut_parity (X Y Z : Finset V) (h : ∀ w, w ∈ Z ↔ (w ∈ X ↔ w ∉ Y)) :
    2 ∣ #(G.cut X) + #(G.cut Y) + #(G.cut Z) := by
  simp only [G.card_cut, ← sum_add_distrib]
  refine dvd_sum fun e _ => ?_
  by_cases G.tail e ∈ X <;> by_cases G.head e ∈ X <;> by_cases G.tail e ∈ Y <;> by_cases G.head e ∈ Y <;> simp [*]

/-- An edge from outside `X ∪ Y` into `X ∩ Y` is in the cuts of `X` and `Y`, but not in those of their differences. -/
theorem cut_differences {X Y : Finset V} {a : E} (hX : G.tail a ∉ X ∧ G.head a ∈ X) (hY : G.tail a ∉ Y ∧ G.head a ∈ Y) :
    #(G.cut (X \ Y)) + #(G.cut (Y \ X)) < #(G.cut X) + #(G.cut Y) := by
  simp only [G.card_cut, ← sum_add_distrib]
  refine sum_lt_sum (fun e _ => ?_) ⟨a, mem_univ _, by simp [hX, hY]⟩
  by_cases G.tail e ∈ X <;> by_cases G.head e ∈ X <;> by_cases G.tail e ∈ Y <;> by_cases G.head e ∈ Y <;> simp [*]

/-- The edge `a` enters `X`, and the cut of `X` has exactly `l` edges. -/
def IsTight (l : ℕ) (a : E) (X : Finset V) : Prop := (G.tail a ∉ X ∧ G.head a ∈ X) ∧ #(G.cut X) = l

variable {G} in
theorem IsTight.union (odd : Odd l) (large : G.IsOddEdgeConnected l) {a : E} {X Y : Finset V} (hX : G.IsTight l a X)
    (hY : G.IsTight l a Y) : G.IsTight l a (X ∪ Y) := by
  obtain ⟨entersX, sizeX⟩ := hX
  obtain ⟨entersY, sizeY⟩ := hY
  refine ⟨by simp [entersX, entersY], ?_⟩
  simp only [IsOddEdgeConnected, Nat.odd_iff] at odd large
  -- The cuts of the differences have the same parity, and fewer than 2λ edges together. So both are even.
  have odd_cuts : #(G.cut (X ∩ Y)) % 2 = 1 ∧ #(G.cut (X ∪ Y)) % 2 = 1 := by
    have := G.cut_parity (X ∩ Y) (X \ Y) X fun w => by by_cases h : w ∈ X <;> simp [h]
    have := G.cut_parity (X ∩ Y) (Y \ X) Y fun w => by by_cases h : w ∈ Y <;> simp [h]
    have := G.cut_parity X (Y \ X) (X ∪ Y) fun w => by by_cases h : w ∈ X <;> simp [h]
    have := G.cut_differences entersX entersY
    have := large (X \ Y)
    have := large (Y \ X)
    omega
  -- The cuts of the intersection and the union are odd and have at most 2λ edges together, so λ each.
  have := G.card_cut_union_add_card_cut_inter_le X Y
  have := large _ odd_cuts.1
  have := large _ odd_cuts.2
  omega

/-! ## Splitting off two edges -/

variable [DecidableEq E] {a b : E}

/-- Split off two edges with the same tail. The edge `a` now joins their heads, and `b` becomes a loop. -/
def splitOff (a b : E) : Multigraph V E where
  tail e := if e = a then G.head b else G.tail e
  head e := if e = b then G.tail b else G.head e

private theorem sum_eq_of_pair {K : Type} [AddCommMonoid K] {f g : E → K} {c : K} (ne : a ≠ b)
    (pair : f a + f b = g a + g b + c) (rest : ∀ e, e ≠ a → e ≠ b → f e = g e) : ∑ e, f e = ∑ e, g e + c := by
  rw [← sum_add_sum_compl {a, b} f, ← sum_add_sum_compl {a, b} g, sum_pair ne, sum_pair ne, pair, add_right_comm _ c]
  congr 2
  exact sum_congr rfl fun e he => by simp at he; exact rest e he.1 he.2

theorem card_cut_splitOff (ne : a ≠ b) (tails : G.tail b = G.tail a) {X : Finset V} (outside : G.tail a ∉ X) :
    #(G.cut X) = #((G.splitOff a b).cut X) + if G.head a ∈ X ∧ G.head b ∈ X then 2 else 0 := by
  simp only [Multigraph.card_cut]
  refine sum_eq_of_pair ne ?_ fun e ha hb => by simp [splitOff, ha, hb]
  by_cases ha : G.head a ∈ X <;> by_cases hb : G.head b ∈ X <;> simp [splitOff, ne, ne.symm, tails, outside, ha, hb]

variable {G}

/-- The flow on the new edge can be sent along the two old ones. -/
theorem HasCircularFlow.of_splitOff {r : ℝ} (ne : a ≠ b) (tails : G.tail b = G.tail a)
    (h : (G.splitOff a b).HasCircularFlow r) : G.HasCircularFlow r := by
  obtain ⟨two, f, flow, bounds⟩ := h
  refine ⟨two, fun e => if e = b then -f a else f e, fun v => ?_, fun e => by by_cases h : e = b <;> simp [h, bounds]⟩
  rw [← (add_zero _).trans (flow v), boundary_eq, boundary_eq]
  refine sum_eq_of_pair ne ?_ fun e ha hb => by simp [splitOff, ha, hb]
  simp only [splitOff, ne, ne.symm, tails, ite_true, ite_false]
  split_ifs <;> ring

/-- **Lemma 5.1.** At a vertex whose degree is neither 0 nor λ, two edges can be split off so that the graph stays
odd-λ-edge-connected. -/
theorem exists_splitOff [Fintype V] (odd : Odd l) (large : G.IsOddEdgeConnected l) {v : V}
    (source : ∀ e, G.head e = v → G.tail e = v) (nonempty : (G.cut {v}).Nonempty) (degree : #(G.cut {v}) ≠ l) :
    ∃ a ∈ G.cut {v}, ∃ b ∈ G.cut {v}, a ≠ b ∧ (G.splitOff a b).IsOddEdgeConnected l := by
  have leaves (e) : e ∈ G.cut {v} ↔ G.tail e = v ∧ G.head e ≠ v := by
    have := source e
    simp only [G.mem_cut, mem_singleton]
    clear * - this; tauto
  obtain ⟨a, ha⟩ := nonempty
  refine ⟨a, ha, ?_⟩
  by_contra! stuck
  obtain ⟨rfl, -⟩ := (leaves a).1 ha
  -- For any other edge `b` at the vertex, some tight set contains the heads of both `a` and `b`.
  have obstacle (b) (hb : b ∈ G.cut {G.tail a}) (ne : a ≠ b) : ∃ X, G.IsTight l a X ∧ G.head b ∈ X := by
    obtain ⟨X, outside, odd', small⟩ :
        ∃ X, G.tail a ∉ X ∧ Odd #((G.splitOff a b).cut X) ∧ #((G.splitOff a b).cut X) < l := by
      have := stuck b hb ne
      simp only [IsOddEdgeConnected, not_forall, not_le, exists_prop] at this
      obtain ⟨X, bad⟩ := this
      by_cases h : G.tail a ∈ X
      exacts [⟨Xᶜ, by simpa, by rwa [Multigraph.cut_compl]⟩, ⟨X, h, bad⟩]
    have size := G.card_cut_splitOff ne ((leaves b).1 hb).1 outside
    have := large X
    simp only [Nat.odd_iff] at odd odd' this
    split_ifs at size with both
    · exact ⟨X, ⟨⟨outside, both.1⟩, by omega⟩, both.2⟩
    · omega
  have at_v := large {G.tail a}
  have positive := card_pos.2 ⟨a, ha⟩
  rw [Nat.odd_iff] at at_v
  have odd' := Nat.odd_iff.1 odd
  obtain ⟨b, hb, ne⟩ := exists_mem_ne (s := G.cut {G.tail a}) (by omega) a
  -- So a largest tight set `Z` contains all the neighbors of the vertex.
  obtain ⟨Z, tight, largest⟩ := Set.exists_max_image {X | G.IsTight l a X} card (Set.toFinite _)
    ((obstacle b hb ne.symm).imp fun _ => And.left)
  have neighbors (e) (he : e ∈ G.cut {G.tail a}) : G.head e ∈ Z := by
    obtain rfl | ne := eq_or_ne a e
    · exact tight.1.2
    · obtain ⟨X, hX, mem⟩ := obstacle e he ne
      rw [eq_of_subset_of_card_le subset_union_left (largest _ (IsTight.union odd large tight hX))]
      exact mem_union_right _ mem
  -- Then the cut of `Z` splits into two cuts with fewer than λ edges, and one of them is odd.
  have splits : #(G.cut Z) = #(G.cut (insert (G.tail a) Z)) + #(G.cut {G.tail a}) := by
    simp only [G.card_cut, ← sum_add_distrib, mem_insert, mem_singleton]
    refine sum_congr rfl fun e _ => ?_
    have outside := tight.1.1
    have source := source e
    have neighbor := fun h => neighbors e ((leaves e).2 h)
    clear * - outside source neighbor; grind
  have := large (insert (G.tail a) Z)
  rw [Nat.odd_iff] at this
  have := tight.2
  omega

/-! ## The reduction -/

variable (G) in
/-- A circular `r`-flow can be obtained from one in an odd-λ-edge-connected graph with fewer edges. Loops are not counted:
`G.crossing id` is the set of the other edges. -/
def IsReducible (l : ℕ) (r : ℝ) : Prop :=
  ∃ H : Multigraph V E, H.crossing id ⊂ G.crossing id ∧ H.IsOddEdgeConnected l ∧ (H.HasCircularFlow r → G.HasCircularFlow r)

theorem isReducible_of_degree [Fintype V] (odd : Odd l) (large : G.IsOddEdgeConnected l) {v : V}
    (nonempty : (G.cut {v}).Nonempty) (degree : #(G.cut {v}) ≠ l) (r : ℝ) : G.IsReducible l r := by
  obtain ⟨D, source, cuts, edges, flows⟩ : ∃ D : Multigraph V E, (∀ e, D.head e = v → D.tail e = v) ∧ D.cut = G.cut ∧
      D.crossing id = G.crossing id ∧ (D.HasCircularFlow r → G.HasCircularFlow r) := by
    refine ⟨G.reverse (G.head · = v), fun e => ?_, funext (G.cut_reverse _), ?_, fun ⟨two, f, flow, bounds⟩ => ?_⟩
    · by_cases h : G.head e = v <;> simp [reverse, h]
    · ext e
      simp only [mem_crossing, reverse]
      split_ifs
      exacts [ne_comm, Iff.rfl]
    · exact ⟨two, _, fun w => (G.boundary_reverse _ f w).symm.trans (flow w), fun e => by split_ifs <;> simp [bounds]⟩
  rw [IsOddEdgeConnected] at large
  rw [← cuts] at large nonempty degree
  obtain ⟨a, ha, b, hb, ne, large'⟩ := exists_splitOff (G := D) odd large source nonempty degree
  have leaves {e} (he : e ∈ D.cut {v}) : D.tail e = v ∧ v ≠ D.head e := by
    have := source e
    simp only [D.mem_cut, mem_singleton] at he
    clear * - this he; grind
  refine ⟨D.splitOff a b, ?_, large', fun h => flows (h.of_splitOff ne ((leaves hb).1.trans (leaves ha).1.symm))⟩
  rw [← edges]
  refine (ssubset_iff_of_subset fun e he => ?_).2 ⟨b, by simp [leaves hb], by simp [splitOff, ne.symm]⟩
  obtain rfl | not_a := eq_or_ne e a
  · simp [leaves ha]
  obtain rfl | not_b := eq_or_ne e b
  · simp [leaves hb]
  · simpa [splitOff, not_a, not_b] using he

end CircularFlows.Multigraph
