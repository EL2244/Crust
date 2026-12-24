import LearningDnf.Learning.Elimination
import LearningDnf.Learning.FewInputs
import LearningDnf.Learning.Translation
import LearningDnf.Statements
import Shared.Complexity.Boolean.DecisionTree

/-! # Simple facts about learning

Decision trees and small juntas are DNF formulas, so their hardness is enough. Then come the two tests of our definition of a
learner. -/

namespace LearningDnf
open Complexity Filter

variable {N K : ℕ}

/-! ## Smaller classes -/

theorem HardToLearn.mono {C C' : ∀ N, Set (Point N → Bool)} {𝒟 : ∀ N, Set (Law (Point N))} {e : ℕ → ℝ}
    (h : HardToLearn C 𝒟 e) (sub : ∀ m, C (2 ^ m) ⊆ C' (2 ^ m)) : HardToLearn C' 𝒟 e :=
  Eventually.mono h fun m hard ⟨r, A, small, learns⟩ => hard ⟨r, A, small, fun f D mem => learns f D ⟨sub m mem.1, mem.2⟩⟩

/-- A decision tree has one term for each leaf with the value 1. -/
theorem exists_dnf_of_tree {ι : Type} (T : DecisionTree ι Bool) : ∃ F : DNF ι, F.length ≤ T.size ∧ F.eval = T.eval := by
  induction T with
  | leaf b =>
    cases b
    exacts [⟨[], Nat.zero_le _, rfl⟩, ⟨[[]], le_rfl, rfl⟩]
  | query i next ih =>
    choose F few eval using ih
    refine ⟨(F false).map ((i, false) :: ·) ++ (F true).map ((i, true) :: ·), ?_, funext fun x => ?_⟩
    · simpa [DecisionTree.size] using Nat.add_le_add (few false) (few true)
    · cases e : x i <;> simp [DecisionTree.eval, ← eval, DNF.eval, Function.comp_def, e]

/-- A junta has one term for each row of its truth table with the value 1. -/
theorem exists_dnf_of_junta {f : Point N → Bool} (h : f ∈ juntas K N) :
    ∃ F : DNF (Fin N), F.length ≤ 2 ^ K ∧ F.WidthAtMost K ∧ F.eval = f := by
  obtain ⟨S, few, depends⟩ := h
  obtain ⟨F, narrow, short, eval⟩ := ((HasDecisionTree.of_dependsOn S depends).mono few).exists_dnf
  exact ⟨F, short, narrow, funext eval⟩

theorem decisionTrees_subset_dnfs (N : ℕ) : decisionTrees N ⊆ dnfs N := fun _ ⟨T, small, eq⟩ =>
  (exists_dnf_of_tree T).imp fun _ h => ⟨h.1.trans small, h.2.trans eq⟩

theorem log_juntas_subset_dnfs (pos : N ≠ 0) : juntas (Nat.log 2 N) N ⊆ dnfs N := fun _ junta =>
  (exists_dnf_of_junta junta).imp fun _ h => ⟨h.1.trans (Nat.pow_log_le_self 2 pos), h.2.2⟩

/-! ## The known algorithms are learners -/

theorem learnable_of_narrow {C : Set (Point N → Bool)} {S : ℕ} (two : 2 ≤ N) (size : N ^ (21 * (K + 1)) ≤ S)
    (narrow : ∀ f ∈ C, ∃ F : DNF (Fin N), F.WidthAtMost K ∧ F.eval = f) : Learnable C (allDistributions N) S := by
  obtain ⟨A, learns⟩ := Elimination.exists_learner_of_narrow K two size
  refine A.learns_all fun f mem _ _ => ?_
  obtain ⟨F, narrow, rfl⟩ := narrow f mem
  exact learns _ _ (width_termsOverF2 narrow) (isOr_overF2 F)

theorem dnfs_learnable {S : ℕ} (two : 2 ≤ N) (size : N ^ (21 * (K + 1)) ≤ S) (long : N * (N * 2) ≤ 2 ^ K) :
    Learnable (dnfs N) (uniformOnly N) S :=
  let ⟨A, learns⟩ := Elimination.exists_learner_of_dnf K two size long
  A.learns_uniform fun _ mem => learns _ (isDnf_overF2 mem)

theorem trying_all_terms_learns : TryingAllTermsLearns := by
  refine ⟨105, fun m pos => ?_⟩
  have two : 2 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos pos
  have size : (2 ^ m) ^ (21 * (4 * m + 1)) ≤ (2 ^ m) ^ (105 * m) := Nat.pow_le_pow_right m.two_pow_pos (by omega)
  refine ⟨dnfs_learnable two size ?_, learnable_of_narrow two size fun f ⟨F, _, h⟩ => ⟨F, ?_⟩, fun K =>
    learnable_of_narrow (K := K) two (Nat.pow_le_pow_right m.two_pow_pos (by omega)) fun f junta =>
      (exists_dnf_of_junta junta).imp fun _ h => h.2⟩
  · rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · rwa [Nat.log_pow one_lt_two] at h

/-! ## A learner cannot cheat -/

theorem small_learners_fail : SmallLearnersFail := by
  intro e lt_one
  have small : ∀ᶠ x : ℝ in atTop, 2 * (⌊x ^ e⌋₊ : ℝ) + 3 < x := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 lt_one)).eventually_ge_atTop 4, eventually_gt_atTop 6] with x ratio large
    have pos : 0 < x := by linarith
    rw [Real.rpow_sub pos, Real.rpow_one, le_div_iff₀ (by positivity)] at ratio
    linarith [Nat.floor_le (Real.rpow_nonneg pos.le e)]
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually small] with m small learnable
  generalize ⌊((2 : ℝ) ^ m) ^ e⌋₊ = s at small learnable
  exact small.not_ge (mod_cast FewInputs.size_of_learner learnable)

end LearningDnf
