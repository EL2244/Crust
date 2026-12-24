import AESIndependence.Angles.Families

/-!
# Products of projections (Lemma 8.5)

If a few subgroups have small cosines in pairs, then their averages almost commute. After one pass through all of them,
any one can be thought of as the last, so the result is almost fixed by each. By Kassabov's inequality it is then almost
fixed by the group that they generate. We need this only up to a constant factor, so we do not count the pairs that
commute.
-/

noncomputable section
namespace OptimalRounds
open Finset AESIndependence
open scoped RealInnerProductSpace

variable {ι G E : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : ℝ}

/-- Averaging over `Y` moves a vector away from the `X`-fixed ones by at most the cosine. -/
theorem norm_unfixed_avg_le {U X Y : Subgroup G} (cos : CosLE U X Y e) (ρ : OrthRep G E) (v : E) :
    ‖ρ.avg Y v - ρ.avg X (ρ.avg Y v)‖ ≤ ‖v - ρ.avg X v‖ + e * ‖v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ.avg Y (ρ.avg X v)) _).trans ?_
  rw [← map_sub]
  exact add_le_add ((ρ.isProjection Y).norm_le _) (cos.symm.norm_commutator_le ρ v)

/-- **Lemma 8.5(c).** If each of `n` subgroups with cosines at most `e` lies in `G₁` or in `G₂`, and together they
generate `U`, then `G₁` and `G₂` have cosine `O(e)` in `U`. -/
theorem cosLE_of_family [Fintype ι] {X : ι → Subgroup G} {U G₁ G₂ : Subgroup G} (he : 0 ≤ e)
    (pairs : ∀ u v, CosLE (X u ⊔ X v) (X u) (X v) e) (sides : ∀ u, X u ≤ G₁ ∨ X u ≤ G₂) (left : G₁ ≤ U) (right : G₂ ≤ U)
    (generate : U ≤ ⨆ u, X u) : CosLE U G₁ G₂ (2 * Fintype.card ι ^ 2 * e) := by
  classical
  have n_le : (Fintype.card ι : ℝ) ≤ Fintype.card ι ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  set n := (Fintype.card ι : ℝ)
  rcases le_total (1 / 2) (n * e) with large | small
  · exact .of_one_le left right (by nlinarith)
  refine ⟨left, right, by positivity, fun ρ f g hf hg mean => ?_⟩
  -- Average `f` over the subgroups of `G₂`, one after another. This does not change its inner product with `g`.
  have pass (S : Finset ι) (hS : ∀ u ∈ S, X u ≤ G₂) : ∃ v, ‖v‖ ≤ ‖f‖ ∧ ρ.avg G₂ v = ρ.avg G₂ f ∧
      ∀ u, u ∈ S ∨ X u ≤ G₁ → ‖v - ρ.avg (X u) v‖ ≤ #S * (e * ‖f‖) := by
    induction S using Finset.induction with
    | empty => exact ⟨f, le_rfl, rfl, fun u hu => by simp [(hf.mono (hu.resolve_left (notMem_empty u))).avg_eq]⟩
    | insert w S new ih =>
      obtain ⟨v, short, same, almost⟩ := ih fun u hu => hS u (mem_insert_of_mem hu)
      refine ⟨ρ.avg (X w) v, ((ρ.isProjection _).norm_le v).trans short,
        (ρ.avg_avg_of_ge (hS w (mem_insert_self w S)) v).trans same, fun u hu => ?_⟩
      rw [mem_insert, or_assoc] at hu
      rcases hu with rfl | earlier
      · rw [ρ.avg_idem, sub_self, norm_zero]
        positivity
      · rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul]
        exact (norm_unfixed_avg_le (pairs u w) ρ v).trans (add_le_add (almost u earlier) (by gcongr))
  obtain ⟨v, -, same, almost⟩ := pass {u | X u ≤ G₂} (by simp)
  have each (u : ι) : ‖v - ρ.avg (X u) v‖ ≤ n * (e * ‖f‖) :=
    (almost u (by simpa using (sides u).symm)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by positivity))
  have kassabov := ρ.almost_fixed_of_row_sums (X := X) (e := fun _ _ => e) (d := 1 / 2) (fun u v _ => pairs u v)
    (fun _ => he) (fun _ _ => rfl) (fun _ => by simpa using small) v
  rw [← ρ.avg_avg_of_ge generate, ← ρ.avg_avg_of_ge right, same, ρ.avg_avg_of_ge right, mean, map_zero,
    sub_zero] at kassabov
  have total : ∑ u, ‖v - ρ.avg (X u) v‖ ^ 2 ≤ n ^ 2 * (n * (e * ‖f‖)) ^ 2 :=
    (sum_le_sum fun u _ => pow_le_pow_left₀ (norm_nonneg _) (each u) 2).trans
      (by simpa using mul_le_mul_of_nonneg_right n_le (sq_nonneg (n * (e * ‖f‖))))
  have short : ‖v‖ ≤ 2 * n ^ 2 * e * ‖f‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith [sq_nonneg ‖v‖])
  rw [← hg.inner_avg, ← same, hg.inner_avg, ← mul_assoc]
  exact (real_inner_le_norm v g).trans (mul_le_mul_of_nonneg_right short (norm_nonneg g))

end OptimalRounds
