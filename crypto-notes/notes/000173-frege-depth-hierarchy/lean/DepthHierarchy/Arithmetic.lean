import DepthHierarchy.Statements
import DepthHierarchy.Arithmetic.Provable
import DepthHierarchy.Arithmetic.Unprovable
import Shared.LinearAlgebra.GrowthTactic
/-!
# Separating the theories and their search problems (Sections 7 and 17)

Level `d + 2` proves that `η_d(a)` always has a false clause (`exists_falseClauseProblem`), but the search for one has no short
reduction to a problem of level `d + 1` (`no_short_reduction`). It has a short reduction to itself, so it is not of that level.
-/
namespace DepthHierarchy
open Complexity Arithmetic

namespace Arithmetic
variable {d a k : ℕ} {P Q : Formula 2} {unsat : Formula 1}

/-- A reduction from `P` is one from the search for a false clause of `η_d(a)`. -/
theorem FalseClauseProblem.searchReduction (H : FalseClauseProblem d P unsat) (pos : a ≠ 0) (R : Reduction P a Q k) :
    Nonempty (SearchReduction (eta d a) Q k) := by
  obtain ⟨var, clause, finds⟩ := H.finds a pos
  have renamed {β} {f : (ℕ → Bool) → β} (h : HasDecisionTree f k) : HasDecisionTree (fun ξ => f fun v => ξ (var v)) k := by
    simpa using h.comp fun v => .input (var v)
  obtain ⟨I, I_shallow, I_eval⟩ := renamed R.input_shallow
  choose A A_shallow A_eval using fun v => renamed (R.oracle_shallow v)
  choose B B_shallow B_eval using fun y => (renamed (R.solution_shallow y)).map clause
  refine ⟨I, A, B, fun ξ => I_eval ▸ R.input_short _, I_shallow, A_shallow, B_shallow, fun ξ y h => ?_⟩
  simp only [I_eval, A_eval, B_eval] at h ⊢
  exact finds ξ _ (R.correct _ y h)

/-- Every reduction from the search for a false clause to a problem of the level below has complexity `a^Ω(1)`. -/
theorem FalseClauseProblem.hard (H : FalseClauseProblem d P unsat) (hQ : IsSigma 1 Q) (total : ProvesTotal (d + 1) Q) :
    ∃ c : ℕ, ∀ a k, Reduction P a Q k → a ≤ (k + 2) ^ c := by
  obtain ⟨c, hard⟩ := no_short_reduction d hQ total
  refine ⟨c, fun a k R => ?_⟩
  by_cases zero : a = 0
  · exact zero ▸ Nat.zero_le _
  exact (H.searchReduction zero R).elim (hard a k)

/-- Every problem reduces to itself. -/
def Reduction.refl (P : Formula 2) (short : a.size ≤ k + 1) : Reduction P a P (k + 1) where
  input _ := a
  oracle v α := α v
  solution y _ := y
  input_short _ := short
  input_shallow := .const a
  oracle_shallow v := (HasDecisionTree.input v).mono (Nat.le_add_left 1 k)
  solution_shallow y := .const y
  correct _ _ h := h

end Arithmetic

/-- **Theorem 7.1.** -/
theorem theory_separation : TheorySeparation := by
  rintro (_ | d) hi
  · omega
  obtain ⟨P, unsat, H⟩ := exists_falseClauseProblem d
  refine ⟨unsat, H.sentence_sigma, H.proves, fun proves => ?_⟩
  obtain ⟨c, hard⟩ := H.hard H.problem_sigma (H.total _ proves)
  obtain ⟨m, large⟩ := (show ∀ᶠ m : ℕ in .atTop, (m + 3) ^ c < 2 ^ m by growth).exists
  exact Nat.not_le.2 large (hard (2 ^ m) (m + 1) (.refl P Nat.size_pow.le))

/-- **The search problems of the theories form a strict hierarchy.** -/
theorem search_separation : SearchSeparation := by
  rintro (_ | d) hi
  · omega
  obtain ⟨P, unsat, H⟩ := exists_falseClauseProblem d
  refine ⟨P, H.problem_sigma, H.easy, H.total _ H.proves, fun Q hQ total => ?_⟩
  obtain ⟨c, hard⟩ := H.hard hQ total
  refine ⟨((2 * (c + 1) : ℕ) : ℝ)⁻¹, 3 ^ c + 1, by positivity, fun a k large R => ?_⟩
  have bound := hard a k R
  have two : 2 ≤ k := by
    by_contra small
    have := Nat.pow_le_pow_left (show k + 2 ≤ 3 by omega) c
    omega
  have power : a ≤ k ^ (2 * (c + 1)) := calc
    a ≤ (k + 2) ^ (c + 1) := bound.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ (k ^ 2) ^ (c + 1) := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := by rw [pow_mul]
  rw [← Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (show 2 * (c + 1) ≠ 0 by omega)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast power) (by positivity)

end DepthHierarchy
