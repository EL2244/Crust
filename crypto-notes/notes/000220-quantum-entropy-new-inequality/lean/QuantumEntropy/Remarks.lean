import QuantumEntropy.Cones

/-!
# Three remarks of the introduction

When the inequality is slack, why a constraint would not do in place of the penalty, and what would bring 28 down to 4.
-/

namespace QuantumEntropy
open Finset Filter Topology
variable {α : Type} [DecidableEq α]

/-- **Poor spares make the inequality slack.** Once C Δ reaches I(c₁;d₁), it follows from the basic inequalities. -/
theorem Basic.slack {S : Finset System → ℝ} (basic : Basic S) {C : ℝ}
    (poor : info S {original .c} {original .d} ≤ C * penalty S) : 0 ≤ penalizedZY C S := by
  rw [penalizedZY, ZY, sub_add_eq_add_sub, add_sub_assoc, two_mul]
  refine add_nonneg ?_ (sub_nonneg.2 poor)
  repeat' with_reducible apply add_nonneg
  all_goals exact basic.strong_subadditivity _ _ _ (by decide) (by decide) (by decide)

/-! ## A constraint in place of the penalty -/

/-- The table `S`, with `t` bits of independent noise added to each system. -/
def noisy (S : Finset α → ℝ) (t : ℝ) (X : Finset α) : ℝ := S X + t * #X

theorem condEntropy_noisy (S : Finset α → ℝ) (t : ℝ) {X Y : Finset α} (apart : Disjoint X Y) :
    condEntropy (noisy S t) X Y = condEntropy S X Y + t * #X := by
  simp only [condEntropy, noisy, card_union_of_disjoint apart, Nat.cast_add]
  ring

theorem basic_noisy {S : Finset α → ℝ} (basic : Basic S) {t : ℝ} (ht : 0 ≤ t) : Basic (noisy S t) where
  empty := by simp [noisy, basic.empty]
  strong_subadditivity X Y Z xy xz yz := by
    rw [condInfo, condEntropy_noisy S t xz, condEntropy_noisy S t (disjoint_union_right.2 ⟨xy, xz⟩), add_sub_add_right_eq_sub]
    exact basic.strong_subadditivity X Y Z xy xz yz
  weak_monotonicity X Y Z xy xz yz := by
    rw [condEntropy_noisy S t xy, condEntropy_noisy S t xz, add_add_add_comm]
    exact add_nonneg (basic.weak_monotonicity X Y Z xy xz yz) (by positivity)

/-- Noise raises each of the 172 terms of the penalty. -/
theorem penalty_noisy (S : Finset System → ℝ) (t : ℝ) : penalty (noisy S t) = penalty S + 172 * t := by
  have terms : ∑ v, ∑ i : Fin (familySize v), ∑ _j ∈ univ.erase i, (1 : ℝ) = 172 := by norm_cast
  simp only [← terms, penalty, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [condEntropy_noisy S t (by simpa [eq_comm] using hj), card_singleton, Nat.cast_one, mul_comm]

/-- **The constraint Δ = 0 would not separate the closed cones.** Every table that obeys the basic inequalities is a limit of such
tables with Δ > 0, about which a constrained inequality says nothing. -/
theorem Basic.mem_closure_unconstrained {S : Finset System → ℝ} (basic : Basic S) :
    S ∈ closure {T | Basic T ∧ 0 < penalty T} := by
  have limit : Tendsto (noisy S) (𝓝[>] 0) (𝓝 S) :=
    (Continuous.tendsto' (by unfold noisy; fun_prop) 0 S (by ext; simp [noisy])).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto limit (eventually_nhdsWithin_of_forall fun t (pos : 0 < t) => ⟨basic_noisy basic pos.le, ?_⟩)
  linarith [penalty_noisy S t, (basic.penalty_dominates (by decide)).1]

/-! ## Four systems -/

/-- **The cones would differ for four systems** if the inequality of Zhang and Yeung held for all states.
Whether it does is open. -/
theorem cones_differ_of_zhangYeung (holds : ∀ ρ : State (Fin 4), 0 ≤ ZY ρ.entropy 0 1 2 3) : quantumCone 4 ⊂ basicCone 4 := by
  refine ⟨quantumCone_subset_basicCone 4, fun sub => ?_⟩
  have nonneg := nonneg_on_quantumCone (L := (ZY · 0 1 2 3)) (by unfold ZY info condInfo condEntropy; fun_prop) holds
    (sub (basic_vamosTable ![.a, .b, .c, .d]))
  have violated : ZY (vamosTable ![.a, .b, .c, .d]) 0 1 2 3 = -1 := by
    simp only [ZY, info, condInfo, condEntropy, vamosTable]
    norm_cast
  linarith

end QuantumEntropy
