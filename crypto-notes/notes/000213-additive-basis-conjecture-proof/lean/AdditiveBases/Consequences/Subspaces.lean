import AdditiveBases.Conjecture
/-!
# Theorem 5.1 inside a subspace

The form of the theorem that both applications to graphs use.
-/
namespace AdditiveBases
open Finset Function Submodule

/-- If a family in a subspace `W` contains `2(p - 1)` disjoint spanning sets of `W`, then every member of `W` is a subset sum. -/
theorem mem_subsetSums_of_spanning {E : Type*} {M : Type} {p : ℕ} [hp : Fact p.Prime] [AddCommGroup M] [Module (ZMod p) M]
    [Finite M] {v : E → M} {N : Finset E} {W : Submodule (ZMod p) M} (inside : ∀ e ∈ N, v e ∈ W)
    {T : Fin (2 * (p - 1)) → Finset E} (spans : ∀ i, W ≤ span (ZMod p) (v '' T i)) (within : ∀ i, T i ⊆ N)
    (disjoint : Pairwise (Disjoint on T)) {g : M} (hg : g ∈ W) : g ∈ subsetSums v N := by
  classical
  obtain ⟨π, retracts⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  replace retracts (g : W) : π g = g := LinearMap.congr_fun retracts g
  let A (i) : Multiset W := ∑ e ∈ T i, {π (v e)}
  have generates (i) : span (ZMod p) {g | g ∈ A i} = ⊤ := by
    have le : W ≤ (span (ZMod p) {g | g ∈ A i}).comap π := (spans i).trans <| span_le.2 <|
      Set.image_subset_iff.2 fun e he => subset_span (Multiset.mem_sum.2 ⟨e, he, Multiset.mem_singleton_self _⟩)
    exact eq_top_iff'.2 fun g => retracts g ▸ le g.2
  have exponent : AddMonoid.exponent W ∣ p := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p)
  have basis := (union_of_generating_sets p W hp.out.isPrimePow exponent A fun i => closure_eq_top_of_span (generates i)).1
  rw [← sum_biUnion (disjoint.set_pairwise _), sum_singleton_eq_map, isAdditiveBasis_map] at basis
  obtain ⟨U, hU, sum⟩ := basis ⟨g, hg⟩
  replace hU : U ⊆ N := hU.trans (biUnion_subset.2 fun i _ => within i)
  rw [← map_sum, retracts ⟨_, sum_mem fun e he => inside e (hU he)⟩] at sum
  exact ⟨U, hU, congrArg Subtype.val sum⟩

end AdditiveBases
