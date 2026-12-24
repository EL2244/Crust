import AESIndependence.Word.SpectralGap

/-!
# The gap is positive exactly under (Generation)

If the two keys generate less than the even permutations, then the indicator of what they generate loses no length.
Conversely, a vector that loses little length is almost fixed by both keys, so by their products, and so by the average
of the finitely many even permutations.
-/

noncomputable section
namespace AESIndependence
open Equiv Finset Word

variable {W E : Type} [AddCommGroup W] [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Perm W}

/-- A product of keys before and after `S` moves a vector by at most a multiple of the length that the keys remove. -/
theorem Word.exists_norm_sub_le (ρ : OrthRep (Perm W) E) {g : Perm W}
    (hg : g ∈ Subgroup.closure (Set.range addKey ∪ Set.range fun u => S⁻¹ * addKey u * S)) :
    ∃ C, ∀ f, ‖ρ g f - f‖ ≤ C * √(‖f‖ ^ 2 - ‖ρ.keyed [S] f‖ ^ 2) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    refine ⟨4, fun f => ?_⟩
    have P := ρ.isProjection (translations W)
    have near (u : W) (v w : E) : ‖ρ (addKey u) v - v‖ ≤ 2 * ‖v - ρ.avg (translations W) w‖ := by
      have := norm_sub_le (ρ (addKey u) (v - ρ.avg (translations W) w)) (v - ρ.avg (translations W) w)
      rwa [ρ.norm_map, map_sub, ρ.fixed_avg _ w _ (addKey_mem u), sub_sub_sub_cancel_right, ← two_mul] at this
    have first : ‖f - ρ.avg (translations W) f‖ ≤ √(‖f‖ ^ 2 - ‖ρ.keyed [S] f‖ ^ 2) := Real.le_sqrt_of_sq_le <| by
      rw [P.sq_norm_sub, ← ρ.norm_map S (ρ.avg _ f)]; exact sub_le_sub_left (P.sq_norm_le _) _
    have second : ‖ρ S (ρ.avg (translations W) f) - ρ.keyed [S] f‖ ≤ √(‖f‖ ^ 2 - ‖ρ.keyed [S] f‖ ^ 2) :=
      Real.le_sqrt_of_sq_le <| by
        rw [ρ.keyed_single, P.sq_norm_sub, ρ.norm_map]; exact sub_le_sub_right (P.sq_norm_le _) _
    obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := hg
    · linarith [near u f f, Real.sqrt_nonneg (‖f‖ ^ 2 - ‖ρ.keyed [S] f‖ ^ 2)]
    · have triangle := norm_add_le (ρ S (f - ρ.avg (translations W) f)) (ρ S (ρ.avg (translations W) f) - ρ.keyed [S] f)
      rw [ρ.norm_map, map_sub, sub_add_sub_cancel] at triangle
      have moved : ‖ρ (addKey u) (ρ S f) - ρ S f‖ ≤ 2 * ‖ρ S f - ρ.keyed [S] f‖ := near u _ _
      rw [← ρ.norm_map S]
      simp only [map_sub, ρ.mul_apply, ρ.apply_inv_apply]
      linarith
  | one => exact ⟨0, by simp⟩
  | mul g h _ _ hg hh =>
    obtain ⟨C, hC⟩ := hg
    obtain ⟨D, hD⟩ := hh
    refine ⟨C + D, fun f => ?_⟩
    have triangle := norm_add_le (ρ g (ρ h f - f)) (ρ g f - f)
    rw [ρ.norm_map, map_sub, sub_add_sub_cancel, ← ρ.mul_apply] at triangle
    linarith [hC f, hD f]
  | inv g _ hg =>
    exact hg.imp fun C hC f => by rw [← ρ.norm_map g, map_sub, ρ.apply_inv_apply, norm_sub_rev]; exact hC f

variable [DecidableEq W] [Nontrivial W] (even : translations W ≤ alternatingGroup W)
include even

theorem Generation.spectralGap_pos (h : Generation S) : 0 < spectralGap S := by
  let ρ := OrthRep.onFunctions (Perm W) (Perm W)
  choose C hC using fun g : alternatingGroup W => exists_norm_sub_le ρ (S := S) (h.ge g.2)
  let K := ‖(Fintype.card (alternatingGroup W) : ℝ)⁻¹‖ * ∑ g, C g
  refine lt_of_lt_of_le (show 0 < (K ^ 2 + 1)⁻¹ by positivity) ((le_spectralGap_iff even).2 fun f => ?_)
  have lost := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (ρ.norm_keyed_le [S] f) 2)
  have close : ‖f - ρ.avg (alternatingGroup W) f‖ ≤ K * √(‖f‖ ^ 2 - ‖ρ.keyed [S] f‖ ^ 2) := by
    have : ρ.avg (alternatingGroup W) f - f =
        (Fintype.card (alternatingGroup W) : ℝ)⁻¹ • ∑ g : alternatingGroup W, (ρ g f - f) := by
      rw [sum_sub_distrib, smul_sub, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ρ.avg_apply]
    rw [norm_sub_rev, this, norm_smul, mul_assoc, sum_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun g _ => hC g f)) (norm_nonneg _)
  have := pow_le_pow_left₀ (norm_nonneg _) close 2
  rw [(ρ.isProjection _).sq_norm_sub, mul_pow, Real.sq_sqrt lost] at this
  rw [inv_mul_le_iff₀ (by positivity), add_mul, one_mul]
  exact le_add_of_le_of_nonneg this lost

theorem generation_of_spectralGap_pos (h : 0 < spectralGap S) : Generation S := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (not_not.1 fun smaller => ?_)
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    exacts [even (addKey_mem u), (normalizes_alternating S⁻¹ _).1 (even (addKey_mem u))]
  obtain ⟨f, fixed, moved⟩ := exists_not_fixed smaller
  have before := fixed.mono (X := translations W) fun _ hg => Subgroup.subset_closure (.inl hg)
  have after := fixed.map (Y := translations W) (g := S) fun _ ⟨u, hu⟩ => Subgroup.subset_closure (.inr ⟨u, hu ▸ rfl⟩)
  have := hasGap_spectralGap even S f
  rw [OrthRep.keyed_single, before.avg_eq, after.avg_eq, OrthRep.norm_map, sub_self] at this
  exact (mul_pos h moved).not_ge this

theorem spectralGap_pos_iff : 0 < spectralGap S ↔ Generation S :=
  ⟨generation_of_spectralGap_pos even, Generation.spectralGap_pos even⟩

end AESIndependence
