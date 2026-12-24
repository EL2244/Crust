import CircuitMinimization.Examples.Learning
import CircuitMinimization.Learning.Distinguisher
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Indist
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Birthday
import Shared.Probability.Part

/-! # Tests of the definitions: weak pseudorandom functions

The library's `WeakPRF` has uniform keys and points, and compares the function with a random function. `WeakPrfExists` compares it with
independent bits. The difference shows only if a point is drawn twice. -/

namespace CircuitMinimization
open Complexity Cryptography Filter

/-- Unless a point repeats, the values of a random function are independent bits. -/
theorem close_examples (n q : ℕ) :
    Close (q ^ 2 / 2 ^ n) ((unif (TruthTable n)).bind (examples q)) (((unif (Str n)).prod (unif F2)).iid (Fin q)) := by
  have real : (unif (TruthTable n)).bind (examples q) =
      (unif (Fin q → Str n)).bind fun x => law fun (f : TruthTable n) i => (x i, f (x i)) := Law.bind_comm _ _ _
  have ideal : ((unif (Str n)).prod (unif F2)).iid (Fin q) = (unif (Fin q → Str n)).bind fun x => law fun (y : Str q) i => (x i, y i) := by
    rw [Law.iid, Law.pi_prod, ← unif_pi, ← unif_pi]
    rfl
  rw [real, ideal]
  exact (Close.of_bad _ (bad := fun x => ¬Function.Injective x) fun x distinct =>
    law_comp (law_restrict (not_not.1 distinct)) fun y i => (x i, y i)).mono (pr_not_injective.trans (by simp))

/-- **The usual notion implies ours,** for every exponent δ < 1/2 and every advantage ε < 1/4. -/
theorem weak_prf_of_usual {δ ε : ℝ} (δ_lt : δ < 1 / 2) (ε_lt : ε < 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ∀ (Key : Type) [Finite Key] [Nonempty Key] (F : Key → TruthTable n) (s : ℝ), (∀ k, HasSize (F k) s) →
      WeakPRF F ⌊(2 : ℝ) ^ (δ * n)⌋₊ ⌊(2 : ℝ) ^ (δ * n)⌋₊ ε → WeakPrfExists n s δ := by
  obtain ⟨room, pos, total⟩ : ∃ room : ℝ, 0 < room ∧ ε + room < 1 / 4 := ⟨(1 / 4 - ε) / 2, by linarith, by linarith⟩
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ (δ * n)) ^ 2 ≤ room * 2 ^ n)] with n rare Key _ _ F s small secure
  refine ⟨law F, unif _, by simpa using small, ε + room, total, ?_⟩
  have same (q : ℕ) (f : TruthTable n) : ((unif (Str n)).map fun x => (x, f x)).iid (Fin q) = examples q f := by
    rw [Law.iid, Law.pi_map, ← unif_pi]
    rfl
  simp only [same]
  refine Indist.trans secure ((close_examples n _).mono ?_).indist
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (by gcongr; exact Nat.floor_le (by positivity)) rare

/-- **A random function is a weak pseudorandom function.** So the definition can be met, and its content is the bound on the size. -/
theorem random_function_is_weak_prf {δ : ℝ} (lt : δ < 1 / 2) : ∀ᶠ n : ℕ in atTop, WeakPrfExists n (2 ^ n * (n + 2)) δ :=
  (weak_prf_of_usual lt (ε := 0) (by norm_num)).mono fun n usual => usual (TruthTable n) id _
    (fun f => (HasCirc.table f).mono (Nat.le_floor (by simp))) (Indist.refl _)

/-- **The definition can fail.** For δ > 1 the attacker can memorize the function, however large its circuit is. -/
theorem no_weak_prf_for_large_exponent {δ : ℝ} (large : 1 < δ) : ∀ᶠ n : ℕ in atTop, ∀ s, ¬WeakPrfExists n s δ := by
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, 4 * 2 ^ n * (2 * n + 3) + 1 ≤ (2 : ℝ) ^ (δ * n))]
    with n room s ⟨F, D, small, ε, lt, secure⟩
  exact lt.not_ge ((learnable_by_memorizing n _).distinguish (Nat.le_floor (by exact_mod_cast room)) small secure)

/-- **Learning can be hard.** For δ < 1/2, arbitrary functions are not learnable in size 2^(δ n). -/
theorem learning_all_functions_is_hard {δ : ℝ} (pos : 0 < δ) (lt : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, LearningIsHard n (2 ^ n * (n + 2)) δ := by
  obtain ⟨δ', above, below⟩ := exists_between lt
  filter_upwards [random_function_is_weak_prf below, (by growth : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (δ * n) + 1 ≤ (2 : ℝ) ^ (δ' * n))]
    with n ⟨F, D, small, ε, lt, secure⟩ room easy
  refine lt.not_ge (easy.distinguish (Nat.le_floor ?_) small secure)
  push_cast
  linarith [Nat.floor_le (a := (2 : ℝ) ^ (δ * n)) (by positivity)]

end CircuitMinimization
