import DegreeFalls.Curve.Interpolation.Forest

/-!
# The end of a branch: each variable pays for one tie

When all variables have been given generic values, the Horace method needs a solution of the interpolation problem that
does not vanish at these values. Lemma 6.5 gives it as an explicit product, with one factor for each variable. Take a
leaf `t` of the forest of ties. Its factor takes care of all pairs that contain `t`. It is first written on the curve,
where vanishing at the `N` points costs degree `N` and each pair `{t, v}` costs `kₜ kᵥ`, and then descends to the line
of `t`. Now remove the leaf and repeat.

The solution is also made to vanish *beside* each tie, where one of the two variables keeps its value and the other
moves to another point of the same fibre. This separates the points of a fibre in the Horace step, at no extra cost.
-/

namespace DegreeFalls.Curve
open Finset Function

variable {K V : Type} [Field K]

/-- `F` vanishes wherever the variables `v` and `v'` are both at the point `u` of the curve. -/
def VanishesAt (φ : V → Cover K) (F : (V → K) → K) (v v' : V) (u : K) : Prop :=
  ∀ η, η v = φ v u → η v' = φ v' u → F η = 0

namespace Problem
variable (𝓟 : Problem K V)

/-- The graph of all pairs of variables of different colours. The Horace method removes its edges one at a time. -/
def allPairs : SimpleGraph V := .comap 𝓟.colour ⊤

/-- The variables `v` and `v'` are tied at `ξ`, and `u` is a point at which `v` keeps its value and `v'` does not. -/
def BesideTie (ξ : V → K) (v v' : V) (u : K) : Prop :=
  𝓟.φ v u = ξ v ∧ 𝓟.φ v' u ≠ ξ v' ∧ ∃ link, 𝓟.φ v link = ξ v ∧ 𝓟.φ v' link = ξ v'

open Classical in
/-- The degree that `v` needs for one tie and for its pairs in `G` with the variables `R`. Multiplied by `kᵥ`, this is
at most the paper's `N` plus the costs `kᵥ kᵥ'` of the pairs. -/
noncomputable def cost (G : SimpleGraph V) (R : Finset V) (v : V) : ℕ :=
  #𝓟.points / (𝓟.φ v).degree + ∑ v' ∈ R with G.Adj v v', (𝓟.φ v').degree

end Problem

variable [Infinite K] [DecidableEq V]

/-- **One variable pays once for all its pairs.** Let `t` be tied to its set of neighbours `N` only through the given
link. Some polynomial is `1` at these values, and vanishes wherever `t` and a member of `N` are at the same point of
`S`, or at the same point of the rest of the fibre of the link. Only the degree `d` in `t` depends on the size of
`S`. -/
theorem exists_star (φ : V → Cover K) {t : V} {N : Finset V} {S : Finset K} {ξ : V → K} {link : K} {d : ℕ}
    (hS : link ∉ S) (ht : φ t link = ξ t) (ht₀ : ξ t ≠ 0) (hN₀ : ∀ v ∈ N, ξ v ≠ 0)
    (only : ∀ v ∈ N, ∀ u, φ t u = ξ t → φ v u = ξ v → u = link)
    (budget : #S + ∑ v ∈ N, (φ v).degree * ((φ t).degree - 1) ≤ (φ t).degree * d + ((φ t).degree - 1)) :
    ∃ F, DegreesLE (fun v => (if v ∈ N then (φ t).degree else 0) + if v = t then d else 0) F ∧
      (∀ η, η t = ξ t → (∀ v ∈ N, η v = ξ v) → F η = 1) ∧
      ∀ v ∈ N, ∀ p, (∀ w, φ w p ≠ 0) → p ∈ S ∨ p ≠ link ∧ φ t p = ξ t → VanishesAt φ F t v p := by
  have link₀ : φ t link ≠ 0 := ht ▸ ht₀
  choose W deg_W step using fun v => (φ v).exists_step_equation (φ t)
  -- If some `v` is at `p ∈ S`, then the first product vanishes at `u = p`, and the second on the rest of its fibre.
  let H (η : V → K) (u : K) := (∏ p ∈ S, (u - p)) * ∏ v ∈ N, W v (η v) u
  have deg_H (η : V → K) : DegreeLE ((φ t).degree * d + ((φ t).degree - 1)) (H η) :=
    ((degreeLE_prod_sub S).mul (.prod fun v _ => (deg_W v).2 (η v))).mono budget
  have beside {η : V → K} {v p u} (hv : v ∈ N) (hp : ∀ w, φ w p ≠ 0) (eq : η v = φ v p) (ne : p ≠ u)
      (same : φ t p = φ t u) : H η u = 0 :=
    mul_eq_zero_of_right _ <| prod_eq_zero hv <| (step v _ (eq ▸ hp v) u (same ▸ hp t)).2 ⟨p, eq.symm, ne, same⟩
  have nonzero : H ξ link ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (ne_of_mem_of_not_mem hp hS).symm)
      (prod_ne_zero_iff.2 fun v hv zero => ?_)
    obtain ⟨u, eq, ne, same⟩ := (step v _ (hN₀ v hv) link link₀).1 zero
    exact ne (only v hv u (same.trans ht) eq)
  obtain ⟨B, g, deg_g, descent⟩ := (φ t).exists_descent d link₀
  have value {η : V → K} (eq : η t = ξ t) : ∑ b ∈ B, H η b * g b (η t) = H η link := by
    rw [eq, ← ht]
    exact (descent _ (deg_H η)).1
  refine ⟨fun η => (H ξ link)⁻¹ * ∑ b ∈ B, H η b * g b (η t), .const_mul (.sum fun b hb => ?_) _,
    fun η eq_t eq_N => ?_, fun v hv p hp mem η eq_t eq_v => mul_eq_zero_of_right _ ?_⟩
  · refine (((DegreesLE.prod fun v _ => DegreeLE.degreesLE (((deg_W v).1 b).mono (Nat.sub_le _ 1)) v).const_mul _).mul
      ((deg_g b hb).degreesLE t)).mono fun v => ?_
    rw [sum_ite_eq]
  · have : H η link = H ξ link := congrArg _ (prod_congr rfl fun v hv => by rw [eq_N v hv])
    simp only [value eq_t, this, inv_mul_cancel₀ nonzero]
  · obtain mem | ⟨ne, same⟩ := mem
    · refine (descent _ (deg_H η)).2 _ (eq_t ▸ hp t) fun u hu => ?_
      obtain rfl | ne := eq_or_ne p u
      · exact mul_eq_zero_of_left (prod_eq_zero mem (sub_self p)) _
      · exact beside hv hp eq_v ne (hu.trans eq_t).symm
    · exact (value (eq_t.trans same)).trans (beside hv hp eq_v ne (same.trans ht.symm))

namespace Problem
variable {𝓟 : Problem K V} {ξ : V → K}

/-- The factor for a leaf `t` with the set of neighbours `N`. -/
theorem exists_leaf_factor {t : V} {N : Finset V} {link : K} (ht : 𝓟.IsGeneric t (ξ t))
    (hN : ∀ v ∈ N, 𝓟.IsGeneric v (ξ v)) (hlink : 𝓟.φ t link = ξ t)
    (only : ∀ v ∈ N, ∀ u, 𝓟.φ t u = ξ t → 𝓟.φ v u = ξ v → u = link) :
    ∃ F, DegreesLE (fun v => (if v ∈ N then (𝓟.φ t).degree else 0) +
        if v = t then #𝓟.points / (𝓟.φ t).degree + ∑ v ∈ N, (𝓟.φ v).degree else 0) F ∧
      (∀ η, η t = ξ t → (∀ v ∈ N, η v = ξ v) → F η = 1) ∧
      ∀ v ∈ N, ∀ u, u ∈ 𝓟.points ∨ 𝓟.BesideTie ξ t v u ∨ 𝓟.BesideTie ξ v t u → VanishesAt 𝓟.φ F t v u := by
  classical
  let fibres := N.biUnion fun v => (𝓟.φ v).fibre (ξ v)
  have card : #((𝓟.points ∪ fibres).erase link) ≤ #𝓟.points + ∑ v ∈ N, (𝓟.φ v).degree :=
    card_erase_le.trans <| (card_union_le _ _).trans <| Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun v hv => ((𝓟.φ v).card_fibre (hN v hv).ne_zero).le)) _
  obtain ⟨F, deg, one, zero⟩ := exists_star 𝓟.φ (d := #𝓟.points / (𝓟.φ t).degree + ∑ v ∈ N, (𝓟.φ v).degree)
    (notMem_erase link (𝓟.points ∪ fibres)) hlink ht.ne_zero (fun v hv => (hN v hv).ne_zero) only <| by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (𝓟.φ t).degree_pos.ne'
      have division := Nat.div_add_mod #𝓟.points (k + 1)
      have remainder := Nat.mod_lt #𝓟.points k.add_one_pos
      rw [← sum_mul, hk, Nat.add_sub_cancel, mul_add, mul_comm (k + 1) (∑ v ∈ N, _), mul_add_one]
      omega
  refine ⟨F, deg, one, fun v hv u hu => ?_⟩
  obtain mem | ⟨keeps, moves, u₀, eq_t, eq_v⟩ | ⟨keeps, moves, -⟩ := hu
  · exact zero v hv u (fun _ => 𝓟.ne_zero u mem _) <| .inl <|
      mem_erase.2 ⟨ne_of_mem_of_not_mem mem (ht.notMem_points hlink), mem_union_left _ mem⟩
  · obtain rfl := only v hv u₀ eq_t eq_v
    exact zero v hv u (fun _ => 𝓟.forest.ne_zero _ (ht.mem keeps)) (.inr ⟨fun e => moves (e ▸ eq_v), keeps⟩)
  · exact zero v hv u (fun _ => 𝓟.forest.ne_zero _ ((hN v hv).mem keeps)) <| .inl <| mem_erase.2
      ⟨fun e => moves (e ▸ hlink),
        mem_union_right _ (mem_biUnion.2 ⟨v, hv, ((𝓟.φ v).mem_fibre (hN v hv).ne_zero).2 keeps⟩)⟩

/-- **Lemma 6.5.** For any generic values of the variables `R`, some solution for the pairs
within `R` is `1` at these values, and it charges each variable for its pairs and for one tie. -/
theorem exists_tree_solution {G : SimpleGraph V} (hG : G ≤ 𝓟.allPairs) {R : Finset V}
    (hξ : ∀ v ∈ R, 𝓟.IsGeneric v (ξ v)) :
    ∃ F, DegreesLE (fun v => if v ∈ R then 𝓟.cost G R v else 0) F ∧ (∀ η, (∀ v ∈ R, η v = ξ v) → F η = 1) ∧
      ∀ v ∈ R, ∀ v' ∈ R, G.Adj v v' → ∀ u, u ∈ 𝓟.points ∨ 𝓟.BesideTie ξ v v' u → VanishesAt 𝓟.φ F v v' u := by
  classical
  induction R using Finset.strongInduction with | H R ih => ?_
  obtain rfl | nonempty := R.eq_empty_or_nonempty
  · exact ⟨fun _ => 1, .const 1, fun _ _ => rfl, by simp⟩
  obtain ⟨t, ht, link, hlink, only⟩ := exists_leaf nonempty hξ
  obtain ⟨rest, deg_rest, one_rest, zero_rest⟩ := ih _ (erase_ssubset ht) fun v hv => hξ v (mem_of_mem_erase hv)
  obtain ⟨leaf, deg_leaf, one_leaf, zero_leaf⟩ := exists_leaf_factor (N := {v ∈ R | G.Adj t v}) (hξ t ht)
    (fun v hv => hξ v (mem_filter.1 hv).1) hlink fun v hv => only v (mem_filter.1 hv).1 (hG (mem_filter.1 hv).2)
  refine ⟨fun η => leaf η * rest η, (deg_leaf.mul deg_rest).mono fun v => ?_, fun η hη => ?_,
    fun v hv v' hv' pair u hu η eq eq' => mul_eq_zero.2 ?_⟩
  · obtain rfl | ne := eq_or_ne v t
    · simp [ht, cost]
    by_cases hv : v ∈ R
    · simp only [mem_filter, mem_erase, hv, ne, G.adj_comm t v, ne_eq, not_false_eq_true, true_and, ite_true, ite_false,
        cost, sum_filter, ← add_sum_erase R _ ht]
      omega
    · simp [hv, ne]
  · simp only [one_leaf η (hη t ht) fun v hv => hη v (mem_filter.1 hv).1,
      one_rest η fun v hv => hη v (mem_of_mem_erase hv), mul_one]
  · obtain rfl | ne := eq_or_ne v t
    · exact .inl (zero_leaf v' (mem_filter.2 ⟨hv', pair⟩) u (hu.imp_right .inl) η eq eq')
    obtain rfl | ne' := eq_or_ne v' t
    · exact .inl (zero_leaf v (mem_filter.2 ⟨hv, pair.symm⟩) u (hu.imp_right .inr) η eq' eq)
    · exact .inr (zero_rest v (mem_erase.2 ⟨ne, hv⟩) v' (mem_erase.2 ⟨ne', hv'⟩) pair u hu η eq eq')

end Problem
end DegreeFalls.Curve
