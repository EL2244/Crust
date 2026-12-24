import EarlyWarning.Statements.Sanity
import EarlyWarning.Background.Parameters
import EarlyWarning.Programs.Calculus
import Shared.LinearAlgebra.Numerical

/-!
# The assumption measures what it should

A monotone work factor bounds the ordinary one. And the least work factor of a program lies between `2 ^ 16`, the time to write an
output, and `2 ^ 400`, which a program without any instructions reaches.
-/

noncomputable section
namespace EarlyWarning
open Matrix

/-- The decoder succeeds at least on the downward closed sets, so at least as often as their mean density. -/
theorem monotone_work_factor_is_a_work_factor : MonotoneWorkFactorIsAWorkFactor := by
  rintro ops Coins coins A g c time ⟨-, -, S, -, solves, mean, -⟩ small hard
  have often : (2 : ℝ) ^ (-(c - g)) ≤ decodes fun x => coins.map fun r => (A (x.1, x.2, r)).getD 0 :=
    mean.trans (Law.ex_mono randomCode fun H => (Law.ex_mono coins fun r => Law.pr_mono (randomList Error t)
      (E' := fun x => (A (H, H *ᵥ errorVector x, r)).getD 0 = errorVector x)
      fun x hx => congrArg (·.getD 0) (solves (H, r) x hx)).trans (Law.ex_comm _ _ _).le)
  have := often.trans (hard _ _ time)
  rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos, Real.rpow_le_rpow_left_iff one_lt_two] at this
  push_cast at this
  linarith

namespace EmptyProgram

theorem pr_isRight {ι : Type} [Fintype ι] [Nonempty ι] : ((unif (ι ⊕ ι)).pr fun i => i.isRight) = 1 / 2 := by
  rw [Law.pr_eq, ex_unif, div_eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero) two_ne_zero, Fintype.sum_sum_type]
  simp [mul_two]

theorem size_vector {ι : Type} [Fintype ι] {m n : ℕ} (card : Fintype.card ι = n) : (size (ι → ZMod m) : ℝ) = n := by simp [card]

/-- A program is no faster than writing its output. -/
theorem size_le {ops} {α β : Type} [Words α] [Words β] {A : α → Law β} {T : ℝ} (time : RunsIn ops A T) : size β ≤ T :=
  let ⟨_, _, _, _, cost, _⟩ := time
  (Nat.cast_le.2 (Nat.le_add_left _ _)).trans cost

/-- Return the syndrome as the error vector, in the hope that all the errors lie in the second half, where the matrix is the
identity. -/
def copySyndrome (x : ParityCheck × Syndrome) : ErrorVector := Sum.elim 0 fun i => x.2 (.inl i)

theorem isWiring_copySyndrome : IsWiring copySyndrome :=
  (IsWiring.const 0).sumElim (.pi fun i => IsWiring.id.snd.eval (Sum.inl i))

theorem copySyndrome_eq (X : Matrix Row (Fin k) 𝔽) {e : ErrorVector} (first_half : e ∘ Sum.inl = 0) :
    copySyndrome (parityCheck X, parityCheck X *ᵥ e) = e := by
  rw [parityCheck_mulVec, first_half, mulVec_zero, zero_add]
  exact funext fun | .inl i => (congrFun first_half i).symm | .inr _ => rfl

theorem le_decodes_copySyndrome : (1 / 2) ^ t ≤ decodes fun x => .pure (copySyndrome x) := by
  rw [decodes, randomCode, ex_law, ← pr_isRight (ι := Fin k), ← pr_unif_fst (Ξ := 𝔽), ← pr_randomList_forall]
  refine Law.const_le_ex _ fun X => Law.pr_mono (randomList Error t) fun x second_half =>
    copySyndrome_eq X (e := errorVector x) (funext fun i => errorVector_eq_zero fun a ha same => ?_)
  simpa [same] using second_half a ha

end EmptyProgram

open EmptyProgram in
theorem hardness_depends_on_cost : HardnessDependsOnCost := fun ops => by
  have words : (size ErrorVector : ℝ) = 2 ^ 16 := (size_vector card_position).trans (by norm_num)
  refine ⟨fun A T time => ?_, fun hard => ?_⟩
  · exact (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _).trans
      ((one_le_div (by positivity)).2 (words.ge.trans (size_le time)))
  · have time := (isWiring_copySyndrome.computes ops).runsIn.mono ((zero_add _).trans words).le
    refine (le_decodes_copySyndrome.trans (hard _ _ time)).not_gt ?_
    rw [t_eq]
    numerical

end EarlyWarning
