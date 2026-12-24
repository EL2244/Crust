import MatrixMortality.TwoByTwo.Graph
import MatrixMortality.SL3.Carries

/-! # The paper's two worked examples -/

namespace MatrixMortality

open Complexity

namespace TwoByTwo

/-- The machine with the single rule `(q_in, inc₁, q_halt)`. -/
def oneRule : CounterMachine 2 := ⟨1, 0, fun _ => .inc 0 none⟩

/-- **Example 5.3.** On input 0, that machine has a balanced complete path with 33 inner edges. Phase 0 leaves the marks
17, 16, 16 at `(0, 1)`, `(7, 0)`, `(0, 14)`. -/
theorem example_walk : ∃ π₀ π₁, IsPath (Inner oneRule) (initial oneRule) π₀ (.X none) ∧
    IsPath (Inner oneRule) (.X none) π₁ .Left ∧ Balanced (complete (2 ^ 0) (π₀ ++ π₁)) ∧ (π₀ ++ π₁).length = 33 ∧
    marks 0 (first oneRule (2 ^ 0) :: π₀) = .single (0, 1) 17 + .single (7, 0) 16 + .single (0, 14) 16 := by
  let r : Rule oneRule := ⟨oneRule.start, .inc₁, none⟩
  have hr : r ∈ rules oneRule := .head _
  have once {s z t} (he : Inner oneRule ⟨s, z, t⟩) : IsPath (Inner oneRule) s [⟨s, z, t⟩] t := .cons he .nil
  have loop {s z} (k) (he : Inner oneRule ⟨s, z, s⟩) : IsPath (Inner oneRule) s (.replicate k ⟨s, z, s⟩) s := by
    induction k with
    | zero => exact .nil
    | succ k ih => exact (once he).append ih
  have bounce := (once (.inl (.turn hr))).append <| (loop 6 (.inl (.loop hr))).append <|
    once (.inl (.exit hr (.head _)))
  have down := (once (.inr .toDown)).append <| (once (.inr (.down (.inr rfl)))).append <|
    (loop 12 (.inr (.down (.inl rfl)))).append <| (once (.inr (.down (.inr rfl)))).append <|
    once (.inr (.down (.inl rfl)))
  have right := (once (.inr .toRight)).append <| (loop 6 (.inr (.right (.inl rfl)))).append <|
    (once (.inr (.right (.inr rfl)))).append <| once (.inr .toLeft)
  refine ⟨_, _, bounce, down.append right, ?_, rfl, by simp [first, r, Op.loopStep, List.replicate, add_assoc]⟩
  ext y
  simp [complete, first, last, r, Op.loopStep, List.replicate, Finsupp.single_apply]
  grind

end TwoByTwo

namespace SL3

/-- **Remark 7.3.** Lemma 7.2 is false without the alternating signs. If all four separators have the sign `+`, then
three operations of ratio 1 with wrong exponents give the translation part `6 e₁`. -/
theorem example_signs : translation (
    lambda true true 0 0 * A .zero₁ true ^ 1 * B .zero₁ true ^ 2 *
    lambda false true 0 0 * A .zero₁ false ^ 319603 * B .zero₁ false ^ 320402 *
    lambda true true 0 0 * A .zero₁ true ^ 802 * B .zero₁ true ^ 2 * lambda false true 6 0) = ![6, 0] := by
  have zero : (0 : Fin 2 → ℤ) = ![0, 0] := (vec_zero (i := true)).symm
  have factors (j) : A .zero₁ j = lambda (!j) true 6 6 ∧ B .zero₁ j = lambda j true (-6) (-6) := ⟨rfl, rfl⟩
  have power := @lambda_pow_smul
  have single := @lambda_smul
  simp only [Bool.forall_bool, Bool.not, vec] at factors power single
  simp only [translation_eq_smul_zero, zero, mul_smul, factors, power, single]
  norm_num

end SL3

end MatrixMortality
