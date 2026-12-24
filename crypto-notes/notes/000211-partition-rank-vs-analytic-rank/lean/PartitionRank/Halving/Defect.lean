import PartitionRank.Halving.EnlargedSystem

/-!
# The defect is small (Section 6.3)

The family gives `p` a random deformation `p̂` of high entropy, so `p` has many deformations. There are almost as many
as at a smooth zero whose Jacobian has rank `ρ = ρ₁ + … + ρ_d`.
-/

noncomputable section

namespace PartitionRank

open Function Fintype

variable {K : Type} [Field K] [Fintype K] {d : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : Tensor K d σ} {η : ℝ} {μ : Law (Sample K d σ)}

namespace IsFamily

/-- `H(p̂ | u) ≥ 2^d (n - (1 + η) ρ)`. -/
theorem le_entropy_jet (h : IsFamily F η μ) :
    entropy K μ (·.u) + 2 ^ d * (d * card σ - (1 + η) * ∑ i, F.stepRank μ i) ≤ entropy K μ fun ω => (ω.u, ω.jet) := by
  rw [entropy_chain_tuple, add_le_add_iff_left]
  simpa [← Finset.mul_sum, Finset.sum_sub_distrib] using Finset.sum_le_sum (s := .univ) fun i _ => h.jet_lower i

/-- `H(p | u) ≤ n - ρ`. -/
theorem entropy_point_le (h : IsFamily F η μ) :
    (entropy K μ fun ω => (ω.u, ω.p)) ≤ entropy K μ (·.u) + (d * card σ - ∑ i, F.stepRank μ i) := by
  have confined (i : Fin d) :
      (condEntropy K μ (·.p i) fun ω => (ω.u, tailFrom (i + 1) ω.p)) ≤ card σ - F.stepRank μ i := by
    refine condEntropy_le_of_mulVec_eq_zero K μ _ _ _ (fun _ _ e => ?_)
      fun ω hω => (F.system_mulVec_new ..).trans (h.stages_point hω i.2.le)
    rw [Prod.mk.injEq, tailFrom_eq_iff] at e
    exact F.system_congr (fun j _ => congrFun e.1 j) e.2
  rw [entropy_chain_tuple, add_le_add_iff_left]
  simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum (s := .univ) fun i _ => confined i

/-- Given `u` and `p`, the point `p̂` is one of the deformations that the defect counts. -/
theorem entropy_jet_le (h : IsFamily F η μ) :
    (entropy K μ fun ω => (ω.u, ω.jet)) ≤ (entropy K μ fun ω => (ω.u, ω.p)) +
      μ.ex fun ω => Real.logb (card K) (Nat.card (deformations (Fin d) (F.enlarged ω.u) (uncurry ω.p))) := by
  rw [entropy_chain K μ (fun ω => (ω.u, ω.jet)) (·.jet) (fun ω => (ω.u, ω.p)) fun _ _ => by unfold Sample.p; grind,
    add_le_add_iff_left]
  have deforms (ω) (hω : ω ∈ μ.support) : uncurry ω.jet ∈ deformations (Fin d) (F.enlarged ω.u) (uncurry ω.p) :=
    ⟨fun _ => rfl, fun c => (F.aeval_enlarged ..).trans (congrFun (h.stages ω hω c.1 c.1.2.le) c.2)⟩
  refine (condEntropy_le_ex_logb_card K μ (·.jet) (fun ω => (ω.u, ω.p))
    (fun y => uncurry ⁻¹' deformations (Fin d) (F.enlarged y.1) (uncurry y.2)) deforms).trans_eq ?_
  exact Law.ex_congr _ fun ω => congrArg (fun n : ℕ => Real.logb _ n) <|
    Nat.card_congr ((Equiv.curry _ _ _).symm.subtypeEquiv fun _ => Iff.rfl)

/-- The key inequality `(2^d - 1)(E s - ρ) + E t ≤ 2^d η ρ`, where `s` is the rank of the Jacobian of the enlarged
system at `p` and `t` is its defect. -/
theorem excess_add_defect_le (h : IsFamily F η μ) :
    (2 ^ d - 1) * ((μ.ex fun ω => (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank) - ∑ i, F.stepRank μ i) +
      (μ.ex fun ω => defect (Fin d) (F.enlarged ω.u) (uncurry ω.p)) ≤ 2 ^ d * η * ∑ i, F.stepRank μ i := by
  simp only [defect, Law.ex_sub, Law.ex_const_mul, Law.ex_const, card_fin, card_prod, Nat.cast_mul]
  linarith [h.le_entropy_jet, h.entropy_point_le, h.entropy_jet_le]

end IsFamily

end PartitionRank
