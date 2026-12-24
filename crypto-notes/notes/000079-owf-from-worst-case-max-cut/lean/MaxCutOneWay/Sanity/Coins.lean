import MaxCutOneWay.Definitions.Hardness
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Basic

/-!
# Hardness for randomized circuits is the stronger notion

So the hardness of cliques that follows from that of cuts can be used in Theorem 10.1.
-/

namespace MaxCutOneWay
open MerklePuzzles

/-- A deterministic circuit is a randomized one that tosses no coins. -/
theorem exists_inSize_of_solvedWithoutCoins {P : Problem} {S : ℝ} (h : P.SolvedWithoutCoins S)
    (valid : ∀ x, P.valid x) : ∃ A, InSize A S ∧ P.SolvedBy A := by
  obtain ⟨circuit, small, solves⟩ := h
  choose f same correct using fun x => solves x (valid x)
  refine ⟨fun x => .pure (f x), ?_, fun x _ => le_trans (b := 1) (by norm_num) (ite_eq_left (correct x)).ge⟩
  exact ⟨_, ⟨0, Nat.zero_le _, fun p => circuit p.1, small.comp_proj Complexity.IsProj.id.fst, fun _ => rfl⟩,
    fun x => (law_const _).trans (congrArg Law.pure (same x))⟩

/-- For cuts and for cliques every input is valid, so the second hypothesis holds by definition. -/
theorem HardForRandomCircuits.hardForCircuits {P : ℕ → Problem} {T : ℕ → ℝ} (hard : HardForRandomCircuits P T)
    (valid : ∀ N x, (P N).valid x) : HardForCircuits P T :=
  Filter.Eventually.mono hard fun N hard circuit =>
    let ⟨A, small, solves⟩ := exists_inSize_of_solvedWithoutCoins circuit (valid N)
    hard A small solves

end MaxCutOneWay
