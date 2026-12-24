import LossyFunctions.Cycle.Security
import LossyFunctions.Permutable

/-!
# Closing the cycle

    SZK is hard  →  claw-free functions  →  the collision problem is hard on average  →  it is hard in the worst case
                 →  the construction is secure  →  lossy functions exist  →  SZK is hard

The first arrow is the meter (`Meter/`) and the fourth is the sort (`Sorting/`). The others are short.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter

theorem IsLossyFunction.loses_a_bit {F : ∀ n, TwoModes n} {r : ℕ → ℕ} (h : IsLossyFunction F fun n => r n) (hr : MayKeep r) :
    LossyFunctionExists :=
  let ⟨_, _, _, bounds⟩ := hr
  ⟨F, h.mono (bounds.mono fun _ h => le_sub_iff_add_le.2 (by exact_mod_cast h.2))⟩

theorem main : Main := by
  intro oneWay O P hO hP
  obtain ⟨d, sort⟩ := (eventually_imp_distrib_left.2 (construction_secure oneWay hO hP)).exists
  refine ⟨d, fun S exceeds r hr all few => ?_⟩
  intro Secure
  have secure (hard : SZKHard) : Secure :=
    let ⟨_, clawFree⟩ := clawFree_of_SZKHard oneWay hO hP hard
    sort clawFree.hardOnAverage.hardInWorstCase S exceeds r hr all few
  have lossy (h : Secure) : LossyFunctionExists := h.toIsLossyFunction.loses_a_bit hr
  exact ⟨⟨hardness_is_necessary ∘ lossy, secure⟩, lossy, secure ∘ hardness_is_necessary⟩

theorem parameters_exist : ParametersExist := by
  refine ⟨fun _ => mayKeep_kept, Sizes.exists_exceed, fun P => ?_⟩
  obtain ⟨d, keeps, drops, pairs⟩ := ((keeping_compiles P).and
    ((compiles (droppingLastBit P) (by unfold droppingLastBit; efficient) (by ptime) (by ptime)).and
      (compiles (pairOfPermutations P) (by unfold pairOfPermutations; efficient) (by ptime) (by ptime)))).exists
  exact ⟨d, fun S h => ⟨keeps S h, drops S h, pairs S h⟩⟩

/-- **(iv) implies (v).** -/
theorem lossyTrapdoorFunctions_exist (assumption : Assumption) (hard : HardInWorstCase collisionProblem) (ε : ℝ) (pos : 0 < ε) :
    ∃ F, IsLossyTrapdoorFunction F fun n => (n : ℝ) ^ ε := by
  obtain ⟨O, P, hO, hP⟩ := assumption.ingredients
  obtain ⟨δ, δ_pos, δ_lt⟩ := exists_rat_btwn (lt_min pos one_pos)
  have allowed := mayKeep_kept (ε := δ) (by exact_mod_cast δ_pos) (by exact_mod_cast (lt_min_iff.1 δ_lt).2)
  obtain ⟨d, secure, compiled⟩ := ((construction_secure assumption.2 hO hP hard).and (keeping_compiles P)).exists
  obtain ⟨S, exceeds⟩ := Sizes.exists_exceed d
  obtain ⟨all⟩ := compiled S exceeds (fun n => n) (by efficient)
  obtain ⟨few⟩ := compiled S exceeds _ allowed.1
  exact ⟨_, (secure S exceeds _ allowed all few).mono ((eventually_ge_atTop 1).mono fun n one =>
    (kept_le δ n).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) (lt_min_iff.1 δ_lt).1.le))⟩

/-- **(v) implies (vi).** -/
theorem lossyFunctionExists_of_root {F : ∀ n, TwoModes n} (h : IsLossyFunction F fun n => (n : ℝ) ^ (1 / 2 : ℝ)) :
    LossyFunctionExists := by
  refine ⟨F, h.mono ((eventually_ge_atTop 3).mono fun n three => ?_)⟩
  have three : (3 : ℝ) ≤ n := by exact_mod_cast three
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]
  nlinarith

theorem six_equivalent_statements : SixEquivalentStatements := by
  intro assumption
  obtain ⟨O, P, hO, hP⟩ := assumption.ingredients
  tfae_have 1 → 2 := clawFree_of_SZKHard assumption.2 hO hP
  tfae_have 2 → 3 := fun ⟨_, clawFree⟩ => clawFree.hardOnAverage
  tfae_have 3 → 4 := HardOnAverage.hardInWorstCase
  tfae_have 4 → 5 := lossyTrapdoorFunctions_exist assumption
  tfae_have 5 → 6 := fun h => (h _ one_half_pos).elim fun _ h => lossyFunctionExists_of_root h.toIsLossyFunction
  tfae_have 6 → 1 := hardness_is_necessary
  tfae_finish

theorem worst_case_to_average_case : WorstCaseToAverageCase :=
  ⟨collisionProblem_inSZK, fun assumption => ((six_equivalent_statements assumption).out 1 3).1⟩

end LossyFunctions
