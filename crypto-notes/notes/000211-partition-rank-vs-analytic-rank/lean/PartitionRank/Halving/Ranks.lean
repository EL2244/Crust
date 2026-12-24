import PartitionRank.Halving.Family

/-!
# The ranks stay small (Section 6.2)

If one argument of a point is confined by the others to a subspace of codimension `ρ`, then the point falls at least `ρ`
short of full entropy. The argument that replaces it nearly fills the same subspace, so the shortfall hardly grows.
-/

noncomputable section

namespace PartitionRank

open Fintype

variable {K : Type} [Field K] [Fintype K] {d : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : Tensor K d σ} {η : ℝ} {μ : Law (Sample K d σ)}

/-- The amount `φ` by which the point `(u_{<i}, p_{≥i})` falls short of full entropy. -/
def shortfall (μ : Law (Sample K d σ)) (i : ℕ) : ℝ := d * card σ - entropy K μ fun ω => splice i ω.u ω.p

/-- Replacing `u_i` by `p_i` multiplies the shortfall by at most `1 + η`, and the rank `ρ_i` is part of the
shortfall. -/
theorem IsFamily.shortfall_step (h : IsFamily F η μ) (hη : 0 ≤ η) (i : Fin d) :
    F.stepRank μ i ≤ shortfall μ (i + 1) ∧ shortfall μ i ≤ (1 + η) * shortfall μ (i + 1) := by
  let others (ω : Sample K d σ) (j : {j // j ≠ i}) := splice i ω.u ω.p j
  have others_eq (ω ω') : others ω = others ω' ↔ (∀ j < i, ω.u j = ω'.u j) ∧ ∀ j > i, ω.p j = ω'.p j := by
    rw [funext_iff]
    simp only [others, splice_apply, Subtype.forall]
    grind
  have full : entropy K μ others ≤ (d - 1) * card σ :=
    (entropy_le_finrank K μ others).trans (by simp [Module.finrank_pi_fintype, Nat.cast_sub i.pos])
  have before := entropy_chain K μ (fun ω => splice (i + 1) ω.u ω.p) (·.u i) others fun _ _ => by
    rw [funext_iff]; simp only [others_eq, splice_apply]; grind
  have after := entropy_chain K μ (fun ω => splice i ω.u ω.p) (·.p i) others fun _ _ => by
    rw [funext_iff]; simp only [others_eq, splice_apply]; grind
  have confined : condEntropy K μ (·.u i) others ≤ card σ - F.stepRank μ i :=
    condEntropy_le_of_mulVec_eq_zero K μ _ _ _ (fun _ _ e => ((others_eq _ _).1 e).elim F.system_congr)
      fun ω hω => (F.system_mulVec_old ..).trans (h.stages_point hω i.2)
  have fills : card σ - (1 + η) * F.stepRank μ i ≤ condEntropy K μ (·.p i) others :=
    (h.point_lower i).trans <| condEntropy_le_of_determines K μ _ _ _ fun _ _ e => by
      rw [Prod.mk.injEq, tailFrom_eq_iff] at e
      exact (others_eq _ _).2 ⟨fun j _ => congrFun e.1 j, fun j hj => Sample.p_congr (e.2 j hj)⟩
  rw [shortfall, shortfall, before, after]
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left confined hη, mul_le_mul_of_nonneg_left full hη]

/-- **Lemma 6.2.** Every linear system has rank at most `2r` on average. -/
theorem IsFamily.stepRank_le (h : IsFamily F η μ) (hη : 0 ≤ η) (small : (1 + η) ^ d ≤ 2) (i : Fin d) :
    F.stepRank μ i ≤ 2 * Map.arank F := by
  have grows (m i : ℕ) (hi : i + m = d) : shortfall μ i ≤ (1 + η) ^ m * Map.arank F := by
    induction m generalizing i with
    | zero =>
      have (ω : Sample K d σ) : splice i ω.u ω.p = ω.u := funext fun j => ite_eq_left (by omega)
      simp [shortfall, this, h.start]
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact (h.shortfall_step hη ⟨i, by omega⟩).2.trans
        (mul_le_mul_of_nonneg_left (ih (i + 1) (by omega)) (by linarith))
  refine (h.shortfall_step hη i).1.trans <| (grows (d - (i + 1)) _ (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)).trans small) (Map.arank_nonneg _)

end PartitionRank
