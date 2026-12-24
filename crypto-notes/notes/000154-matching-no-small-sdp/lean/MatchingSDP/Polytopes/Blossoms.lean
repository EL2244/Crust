import MatchingSDP.Formulations.Factorization
import MatchingSDP.Matching.Partners
import Shared.Algebra.Graphs.Basic

/-!
# Approximations of the matching polytope

A set within a factor `1 + ε` of the matching polytope nearly satisfies the blossom inequalities of the odd sets with up
to `1 / (2ε)` vertices. Their slacks at perfect matchings are the entries of the slack matrix with the parameter `1/2`.
-/

namespace MatchingSDP

open Finset Classical Pointwise
open SimpleGraph (isMatching_iff isPerfectMatching_iff)

variable {V W : Type}

/-- `2 x(E[U])`, twice the total weight of the edges inside `U`. -/
def inside (U : Finset V) : (Sym2 V → ℝ) →ₗ[ℝ] ℝ := ∑ u ∈ U, ∑ v ∈ U, .proj s(u, v)

theorem inside_apply (U : Finset V) (x : Sym2 V → ℝ) : inside U x = ∑ u ∈ U, ∑ v ∈ U, x s(u, v) := by simp [inside]

/-- **The blossom inequality** holds on the matching polytope. -/
theorem inside_le {Γ : SimpleGraph V} {U : Finset V} (odd : Odd #U) {x : Sym2 V → ℝ} (hx : x ∈ matchingPolytope Γ) :
    inside U x ≤ #U - 1 := by
  refine polytope_subset (convex_halfSpace_le (inside U).isLinear _) (fun M hM => ?_) hx
  replace hM := isMatching_iff.1 hM
  -- Count the edges of `M` inside `U` in both directions. Their number is even, and at most one starts at each vertex.
  let arcs := {p ∈ U ×ˢ U | s(p.1, p.2) ∈ M}
  have mem {p} : p ∈ arcs ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ s(p.1, p.2) ∈ M := by simp [arcs]
  have count : inside U (incidence M) = #arcs := by
    rw [inside_apply, ← sum_product']
    simp only [incidence_apply, sum_boole, arcs]
  have le : #arcs ≤ #U := card_le_card_of_injOn Prod.fst (fun p hp => (mem.1 hp).1.1) fun p hp q hq eq => by
    have := hM.2 _ (mem.1 hp).2 _ (mem.1 hq).2 p.1 (by simp) (by simp [eq])
    exact Prod.ext eq (Sym2.congr_right.1 (eq ▸ this))
  have even : ∑ _p ∈ arcs, (1 : ZMod 2) = 0 := sum_involution (fun p _ => p.swap) (fun _ _ => rfl)
    (fun p hp _ eq => (Γ.mem_edgeSet.1 (hM.1 (mem.1 hp).2)).ne (congrArg Prod.snd eq))
    (fun p hp => mem.2 ⟨(mem.1 hp).1.symm, Sym2.eq_swap ▸ (mem.1 hp).2⟩) fun _ _ => rfl
  replace even : Even #arcs := by simpa [ZMod.natCast_eq_zero_iff_even] using even
  rw [Set.mem_ofPred_eq, count, le_sub_iff_add_le]
  exact_mod_cast (by grind : #arcs + 1 ≤ #U)

theorem isMatching_image {Γ : SimpleGraph V} {M : Set (Sym2 V)} (h : Γ.IsMatching M) (g : V ↪ W) :
    (⊤ : SimpleGraph W).IsMatching (Sym2.map g '' M) := by
  rw [isMatching_iff] at h ⊢
  constructor
  · refine Set.image_subset_iff.2 (Sym2.ind fun u v he => ?_)
    exact (SimpleGraph.mem_edgeSet _).2 (g.injective.ne (Γ.mem_edgeSet.1 (h.1 he)).ne)
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ w we wf
    obtain ⟨v, ve, rfl⟩ := Sym2.mem_map.1 we
    rw [h.2 e he f hf v ve (by simpa [Sym2.mem_map] using wf)]

variable [Fintype V] {Γ : SimpleGraph V}

/-- In a perfect matching, every vertex of `U` lies on an edge inside `U` or on one that leaves `U`. -/
theorem inside_add_sum_cut {M : Set (Sym2 V)} (h : Γ.IsPerfectMatching M) (U : Finset V) :
    inside U (incidence M) + ∑ e ∈ cut U, incidence M e = #U := by
  obtain ⟨m, hm, rfl⟩ := exists_pairing h
  have : inside U (incidence (pairs m)) = #{v ∈ U | m v ∈ U} := by simp [inside_apply, incidence_apply, hm.mem_pairs]
  rw [this, hm.sum_cut]
  exact_mod_cast card_filter_add_card_filter_not _

/-- A `(1 + ε)`-approximation of the matching polytope of a complete graph needs a formulation as large as the psd rank
of the slack matrix of any subgraph on at most `1 / (2ε)` vertices. -/
theorem PsdRankAtLeast.needsSize_of_approximation {t ε : ℝ} (rank : PsdRankAtLeast (slackMatrix Γ (1 / 2)) t)
    (g : V ↪ W) (hε : 0 ≤ ε) (small : ε * Fintype.card V ≤ 1 / 2) {K : Set (Sym2 W → ℝ)}
    (lower : matchingPolytope ⊤ ⊆ K) (upper : K ⊆ (1 + ε) • matchingPolytope (V := W) ⊤) : NeedsSize K (t - 1) := by
  refine rank.needsSize (fun U => .const ℝ _ (#U.1 - 1 / 2 : ℝ) - (inside (U.1.map g)).toAffineMap)
    (fun M => incidence (Sym2.map g '' M.1)) (fun U y hy => sub_nonneg.2 ?_)
    (fun M => lower (incidence_mem_polytope (isMatching_image (isPerfectMatching_iff.1 M.2).1 g))) fun U M => ?_
  · obtain ⟨x, hx, rfl⟩ := upper hy
    have : ε * #U.1 ≤ ε * Fintype.card V := by gcongr; exact card_le_univ _
    calc inside (U.1.map g) ((1 + ε) • x) = (1 + ε) * inside (U.1.map g) x := map_smul ..
      _ ≤ (1 + ε) * (#U.1 - 1) := by gcongr; simpa using inside_le (U := U.1.map g) (by simpa using U.2) hx
      _ ≤ #U.1 - 1 / 2 := by linarith
  · have : inside (U.1.map g) (incidence (Sym2.map g '' M.1)) = inside U.1 (incidence M.1) := by
      simp only [inside_apply, sum_map, incidence_apply, ← Sym2.map_mk g,
        (Sym2.map.injective g.injective).mem_set_image]
    dsimp only [AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap]
    rw [slackMatrix_apply, this]
    linarith [inside_add_sum_cut M.2 U.1]

end MatchingSDP
