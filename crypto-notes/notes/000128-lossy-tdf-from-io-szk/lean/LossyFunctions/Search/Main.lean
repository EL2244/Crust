import LossyFunctions.Search.Instances
import LossyFunctions.Search.Security

/-!
# Theorem 11.1

In each line, a key is an instance of the search problem (`Instances`), and any instance can be made to pass for a key
(`Keeping`, `TwoToOne` and `Claws`).
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Search

/-- **Theorem 11.1.** -/
theorem search_problems : SearchProblems := by
  intro oneWay O P hO hP
  obtain ⟨d, a, b, c, fits⟩ := ((eventually_imp_distrib_left.2 (keeping_resistsCollisions oneWay hO hP)).and
    ((eventually_imp_distrib_left.2 (droppingLastBit_resistsCollisions oneWay hO hP)).and
    ((eventually_imp_distrib_left.2 (pairOfPermutations_resistsCollisions oneWay hO hP)).and
    (Sizes.eventually_le (f := fun p => 2 * p.1 + 1) (by ptime))))).exists
  refine ⟨d, fun S exceeds => ?_⟩
  replace fits (n) := fits S exceeds n n le_rfl
  exact ⟨fun ε pos lt C =>
      ⟨regularCollisionsHard_of_keeping fits (mayKeep_kept pos lt), fun hard => a hard S exceeds ε pos lt C⟩,
    fun C => ⟨collisionsHard_of_droppingLastBit fits, fun hard => b hard S exceeds C⟩,
    fun C => ⟨clawsHard_of_pairOfPermutations fits, fun hard => c hard S exceeds C⟩⟩

end LossyFunctions
