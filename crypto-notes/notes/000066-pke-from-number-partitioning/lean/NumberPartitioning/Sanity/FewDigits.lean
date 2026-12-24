import NumberPartitioning.Background.UniformReals

/-!
# A circuit cannot cancel many more bits than it reads

Fix all the numbers but one that the signs use. A choice of signs then works only if that number lies in an interval of
length `2δ`, and its `t` digits allow only `2 ^ t` ways to choose.
-/

namespace NumberPartitioning
open Complexity Cryptography MeasureTheory Set
variable {N t : ℕ} {δ : ℝ}

theorem exists_interval (a : Fin N → ℝ) (i : Fin N) (x : Fin N → Coeff 1) :
    ∃ c : ℝ, ∀ {δ y : ℝ}, (x i).val ≠ 0 → |combination x (Function.update a i y)| ≤ δ → y ∈ Icc (c - δ) (c + δ) := by
  obtain ⟨rest, split⟩ : ∃ rest : ℝ, ∀ y, combination x (Function.update a i y) = (x i).val * y + rest :=
    ⟨∑ j ∈ Finset.univ.erase i, (x j).val * a j, fun y => by
      rw [combination, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])⟩
  refine ⟨-(x i).val * rest, fun {δ y} used small => ?_⟩
  rw [split, abs_le] at small
  obtain sign | sign : (x i).val = 1 ∨ (x i).val = -1 := by have := (x i).bounded; omega
  all_goals
    simp only [sign, Int.cast_neg, Int.cast_one] at small ⊢
    constructor <;> linarith [small.1, small.2]

theorem integral_success_le (A : (Fin N → Str t) → Law (Fin N → Coeff 1)) (nonneg : 0 ≤ δ) (i : Fin N) :
    ∫ a, success A (fun x => (x i).val ≠ 0) δ a ∂uniformList N ≤ 2 ^ t * (2 * δ) := by
  refine (integral_pi_update i (measurable_success A δ) (integrable_success A δ)).trans_le
    ((le_abs_self _).trans (abs_integral_le_const fun a => ?_))
  rw [abs_of_nonneg (integral_nonneg fun _ => Law.pr_nonneg _ _)]
  choose c inside using exists_interval a i
  let given (d : Str t) : Law (Fin N → Coeff 1) := A (Function.update (fun j => leadingDigits t (a j)) i d)
  let hits (x : Fin N → Coeff 1) : ℝ → ℝ := (Icc (c x - δ) (c x + δ)).indicator 1
  have hits_nonneg (x y) : 0 ≤ hits x y := indicator_nonneg (fun _ _ => zero_le_one) y
  have integrable (d x) : Integrable (fun y => (given d).mass x * hits x y) (volume.restrict (Icc 0 1)) :=
    ((integrable_const 1).indicator measurableSet_Icc).const_mul _
  have short (x) : ∫ y in Icc 0 1, hits x y ≤ 2 * δ := by
    rw [integral_indicator_one measurableSet_Icc]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith)
      ((Measure.restrict_apply_le _ _).trans (Real.volume_Icc.trans (congrArg _ (by ring))).le)
  refine (integral_mono_of_nonneg (.of_forall fun _ => Law.pr_nonneg _ _)
    (integrable_finsetSum Finset.univ fun d _ => integrable_finsetSum Finset.univ fun x _ => integrable d x)
    (.of_forall fun y => ?_)).trans ?_
  · simp only [← Law.ex_eq_sum_mass]
    refine le_trans ?_ (Finset.single_le_sum (fun d _ => Law.ex_nonneg _ _ fun x => hits_nonneg x y)
      (Finset.mem_univ (leadingDigits t y)))
    simp only [Function.apply_update fun _ => leadingDigits t]
    exact Law.pr_le_ex _ (fun x => hits_nonneg x y) fun x hx => (indicator_of_mem (inside x hx.1 hx.2) fun _ => (1 : ℝ)).ge
  · rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun x _ => integrable d x]
    refine le_trans (Finset.sum_le_sum (g := fun _ => 2 * δ) fun d _ => ?_) (by simp)
    rw [integral_finsetSum _ fun x _ => integrable d x]
    simp only [integral_const_mul]
    rw [← Law.ex_eq_sum_mass]
    exact Law.ex_le_const _ short

end NumberPartitioning
