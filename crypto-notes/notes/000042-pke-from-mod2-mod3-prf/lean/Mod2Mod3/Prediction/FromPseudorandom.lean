import Mod2Mod3.Prediction.Basic
import Shared.Cryptography.Indist
import Shared.Probability.Part

/-! # A weak pseudorandom function is unpredictable

A predictor gives a test: run it on all examples but one, and see whether it gets that one right. For a random function it
rarely does, unless the input is among those that it has seen. -/

namespace Mod2Mod3
open Complexity Cryptography

variable {K X Y ι : Type} [Finite K] [Nonempty K] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype ι]

/-- The value of a random function at a new input is independent of the examples. -/
theorem pr_guess_new_value_le (A : (ι → X × Y) × X → Y) {x : ι → X} {x' : X} (new : ∀ i, x i ≠ x') :
    ((unif (X → Y)).pr fun f => A (examplesAt f x, x') = f x') ≤ 1 / Fintype.card Y := by
  classical
  refine (isPart_update (K := fun _ : X => Y) x').pr_le fun f => ?_
  have same (y : Y) : examplesAt (Function.update f x' y) x = examplesAt f x := funext fun i => by simp [examplesAt, new i]
  rw [← pr_unif_eq (A (examplesAt f x, x'))]
  exact Law.pr_mono _ fun y right => by simpa [same] using right.symm

/-- Nothing predicts a random function, whatever its size. -/
theorem le_error_of_random (A : (ι → X × Y) × X → Y) :
    1 - 1 / (Fintype.card Y : ℝ) - Fintype.card ι / Fintype.card X ≤ (unif (X → Y)).ex fun f => error A f fun x => x := by
  classical
  have seen : ((unif ((ι → X) × X)).pr fun c => ∃ i, c.2 = c.1 i) ≤ Fintype.card ι / Fintype.card X := by
    rw [pr_unif_prod, div_eq_mul_one_div]
    exact Law.ex_le_const _ fun x => Law.pr_exists_le_card_mul_const _ fun i => (pr_unif_eq (x i)).le
  have wrong (c : (ι → X) × X) : 1 - 1 / (Fintype.card Y : ℝ) - (if ∃ i, c.2 = c.1 i then 1 else 0) ≤
      (unif (X → Y)).pr fun f => ¬A (examplesAt f c.1, c.2) = f c.2 := by
    split_ifs with old
    · exact le_trans (by linarith [show 0 ≤ 1 / (Fintype.card Y : ℝ) by positivity]) (Law.pr_nonneg ..)
    · rw [Law.pr_not]
      linarith [pr_guess_new_value_le A (x := c.1) (x' := c.2) fun i same => old ⟨i, same.symm⟩]
  calc _ ≤ (unif ((ι → X) × X)).ex fun c => 1 - 1 / (Fintype.card Y : ℝ) - if ∃ i, c.2 = c.1 i then 1 else 0 := by
        rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq]
        linarith
    _ ≤ _ := Law.ex_mono _ wrong
    _ = _ := Law.ex_comm ..

/-- A predictor does no better on a weak pseudorandom function than on a random function, up to the advantage ε. -/
theorem mildlyUnpredictable_of_weakPRF [Bits X] [Bits Y] [Faithful Y] {F : K → X → Y} {Z Z' : ℕ} {ε : ℝ}
    (h : WeakPRF F Z' Z' ε) (room : Z + 2 * len Y + 1 ≤ Z') :
    MildlyUnpredictable F uniformInputs Z (1 - ε - 1 / Fintype.card Y - Z / Fintype.card X) := by
  classical
  intro ι _ few A small
  obtain ⟨e⟩ : Nonempty (Option ι ↪ Fin Z') := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let test (w : Fin Z' → X × Y) : F2 := if A (fun i => w (e (some i)), (w (e none)).1) = (w (e none)).2 then 1 else 0
  have test_small : HasCirc test Z' :=
    (HasCirc.eqTest (t := 0) (small.comp_proj (by fun_prop)) (IsProj.hasCirc (by fun_prop))).mono (by omega)
  have inputs : (law fun x : Fin Z' → X => (fun i => x (e (some i)), x (e none))) = unif ((ι → X) × X) :=
    (law_comp (law_restrict (Ω := X) e.injective) fun x => (fun i => x (some i), x none)).trans <| law_bijective <|
      Function.bijective_iff_has_inverse.2 ⟨fun c o => o.elim c.2 c.1, fun x => funext fun o => by cases o <;> rfl, fun _ => rfl⟩
  have rejects (f : X → Y) : ((examples Z' f).pr fun w => test w = 0) = error A f fun x => x := by
    rw [error, ← inputs]
    exact (unif (Fin Z' → X)).pr_congr fun x => one_ne_zero.ite_eq_right_iff
  have close := (abs_le.1 (Indist.accept h test_small 0)).1
  simp only [Law.pr_bind, ex_law, rejects] at close
  have fewer : (Fintype.card ι : ℝ) / Fintype.card X ≤ Z / Fintype.card X := by gcongr
  show _ ≤ (unif K).ex fun k => error A (F k) fun x => x
  linarith [le_error_of_random A]

end Mod2Mod3
