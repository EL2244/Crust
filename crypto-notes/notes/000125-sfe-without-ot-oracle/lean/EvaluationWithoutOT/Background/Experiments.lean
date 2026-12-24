import EvaluationWithoutOT.Background.Algorithms
import Shared.Probability.Basic

/-! # The mean output of an experiment -/

namespace EvaluationWithoutOT
variable {Q R : Type} {ok : Set Q} {n : ℕ}

theorem IsExperiment.le_one {φ : (Q → R) → ℝ} (h : IsExperiment ok n φ) (O : Q → R) : φ O ≤ 1 := by
  obtain ⟨G, each, mean⟩ := h
  exact (mean O).trans_le (Law.ex_le_const_support _ fun g hg => ((each g hg).2 O).2)

theorem IsExperiment.one_sub {φ : (Q → R) → ℝ} (h : IsExperiment ok n φ) : IsExperiment ok n fun O => 1 - φ O := by
  obtain ⟨G, each, mean⟩ := h
  refine ⟨G.map fun g O => 1 - g O, fun _ mem => ?_, fun O => by simp [Law.ex_sub, mean]⟩
  obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨few, range⟩ := each g hg
  exact ⟨few.map (1 - ·), fun O => ⟨sub_nonneg.2 (range O).2, sub_le_self _ (range O).1⟩⟩

end EvaluationWithoutOT
