import AESIndependence.Angles.Families

/-!
# From pairs of steps to all of them (Section 3.3)

Let a few groups have small cosines in pairs, and let all but the last fix a vector. After the average over the last,
the vector is still almost fixed by each of the others. Kassabov's inequality (Lemma 8.5(a)) then makes it almost fixed
by everything that they generate. The number of steps needed to reach an element of that group plays no part.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence
open Subgroup (normalizer)

variable {G E : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E}

/-- The groups in `near` and `far` fix `f`, and with `Y` they generate `U`. The average over `Y` disturbs each group in
`near` by `e`, and those in `far` not at all. So it is within about `e √(near.length)` of a vector that `U` fixes. -/
theorem one_more_group {ρ : OrthRep G E} {Y U : Subgroup G} {near far : List (Subgroup G)} {e k : ℝ}
    (he : 0 ≤ e) (hk : 0 ≤ k)
    (pairs : (Y :: (near ++ far)).Pairwise fun X X' => CosLE (X ⊔ X') X X' e)
    (harmless : ∀ X ∈ far, X ≤ normalizer Y)
    (generate : ∀ H, (∀ X ∈ Y :: (near ++ far), X ≤ H) → U ≤ H)
    (fixed : ∀ X ∈ near ++ far, ρ.Fixed X f)
    (room : near.length < k ^ 2 * (1 - (Y :: (near ++ far)).length * e)) :
    ‖ρ.avg Y f - ρ.avg U (ρ.avg Y f)‖ ≤ k * e * ‖f‖ := by
  set family := Y :: (near ++ far)
  let defect (X : Subgroup G) : ℝ := ‖ρ.avg Y f - ρ.avg X (ρ.avg Y f)‖ ^ 2
  have margin : 0 < 1 - family.length * e := pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt room) (sq_nonneg k)
  have each_almost : (family.map defect).sum ≤ near.length * (e * ‖f‖) ^ 2 := by
    have of_near (X) (hX : X ∈ near) : defect X ≤ (e * ‖f‖) ^ 2 := by
      have mem := List.mem_append_left far hX
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact ((List.rel_of_pairwise_cons pairs mem).symm.norm_avg_sub_le ρ (fixed X mem)).trans
        (mul_le_mul_of_nonneg_left ((ρ.isProjection Y).compl.norm_le f) he)
    have of_far (X) (hX : X ∈ far) : defect X = 0 := by
      simp [defect, ((fixed X (List.mem_append_right near hX)).avg (harmless X hX)).avg_eq]
    have of_last : defect Y = 0 := by simp [defect]
    simpa [family, of_last, List.sum_eq_zero (List.forall_mem_map.2 of_far)] using
      List.sum_le_length_nsmul (near.map defect) _ (List.forall_mem_map.2 of_near)
  have kassabov : (1 - family.length * e) * defect (⨆ u, family.get u) ≤ (family.map defect).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    refine ρ.almost_fixed_of_row_sums (X := family.get) (e := fun _ _ => e) (fun u v ne => ?_) (fun _ => he)
      (fun _ _ => rfl) (by simp) _
    obtain lt | lt := ne.lt_or_gt
    exacts [List.pairwise_iff_get.1 pairs u v lt, (List.pairwise_iff_get.1 pairs v u lt).swap]
  have generated : defect U ≤ defect (⨆ u, family.get u) := by
    have le := generate (⨆ u, family.get u) (List.forall_mem_iff_get.2 (le_iSup _))
    simp only [defect, (ρ.isProjection _).sq_norm_sub]
    linarith [ρ.sq_norm_avg_anti le (ρ.avg Y f)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_left ?_ margin)
  calc (1 - family.length * e) * defect U
    _ ≤ near.length * (e * ‖f‖) ^ 2 :=
      (mul_le_mul_of_nonneg_left generated margin.le).trans (kassabov.trans each_almost)
    _ ≤ k ^ 2 * (1 - family.length * e) * (e * ‖f‖) ^ 2 := by gcongr
    _ = (1 - family.length * e) * (k * e * ‖f‖) ^ 2 := by ring

/-! A bias averages to zero over the even permutations. It still does after any permutation or average. -/

variable {V : Type} [Fintype V] [DecidableEq V] {ρ : OrthRep (Equiv.Perm V) E}

theorem avg_alternating_map {g : Equiv.Perm V} (bias : ρ.avg (alternatingGroup V) f = 0) :
    ρ.avg (alternatingGroup V) (ρ g f) = 0 := by
  rw [ρ.avg_map_comm (Subgroup.le_normalizer_of_normal (Subgroup.mem_top g)), bias, map_zero]

theorem avg_alternating_avg {X : Subgroup (Equiv.Perm V)} (bias : ρ.avg (alternatingGroup V) f = 0) :
    ρ.avg (alternatingGroup V) (ρ.avg X f) = 0 := by
  rw [ρ.avg_comm Subgroup.le_normalizer_of_normal, bias, map_zero]

end OptimalRounds.FourWords
