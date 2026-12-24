import OneKey.ThreeRounds.Sample

/-!
# Which chains survive the sampling

A family of chains is indexed by the keys `k ∈ G`. Chain `k` has the ends `left k` and `right k`, and it survives if both
are sampled. If the family is small and its members overlap little, then one of them survives about as often as the union
bound says.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Finset Real

variable {X K Ω : Type} [Fintype X] [DecidableEq X] {p p' : ℝ} {V U : Finset X}

/-- Bonferroni's inequality, with the diagonal left in the double sum. -/
theorem bonferroni (μ : Law Ω) (G : Finset K) (E : K → Ω → Prop) :
    ∑ k ∈ G, (3 * μ.pr (E k) - ∑ k' ∈ G, μ.pr fun ω => E k ω ∧ E k' ω) / 2 ≤ μ.pr fun ω => ∃ k ∈ G, E k ω := by
  classical
  simp only [Law.pr_eq, ← Law.ex_sum, ← Law.ex_const_mul, ← Law.ex_sub, ← Law.ex_div_const]
  refine μ.ex_mono fun ω => ?_
  have both (k k' : K) : (if E k ω ∧ E k' ω then (1 : ℝ) else 0) = (if E k' ω then 1 else 0) * if E k ω then 1 else 0 := by
    by_cases h : E k ω <;> simp [h]
  simp only [both, ← sum_mul, ← sub_mul, ← sum_div, ← mul_sum, sum_boole]
  split_ifs with h
  · obtain le | le := Nat.lt_or_ge #{k ∈ G | E k ω} 2
    · have : (#{k ∈ G | E k ω} : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ le
      nlinarith
    · have : (2 : ℝ) ≤ #{k ∈ G | E k ω} := by exact_mod_cast le
      nlinarith
  · simp [filter_eq_empty_iff.2 fun k hk e => h ⟨k, hk, e⟩]

theorem pr_both_mem_sample (h0 : 0 ≤ p) (h1 : p ≤ 1) {x y : X} (hx : x ∈ V) (hy : y ∈ V) :
    ((sample p V).pr fun S => x ∈ S ∧ y ∈ S) = if y = x then p else p ^ 2 := by
  split_ifs with eq
  · simpa [eq] using pr_mem_sample h0 h1 hx
  · simpa [insert_subset_iff, card_pair (Ne.symm eq)] using
      pr_subset_sample (S := {x, y}) (A := V) h0 h1 (by simp [insert_subset_iff, hx, hy])

/-- The chains have distinct left ends, and each shares its right end with at most `c` others. -/
theorem pr_some_survives (h0 : 0 ≤ p) (h1 : p ≤ 1) (h0' : 0 ≤ p') (h1' : p' ≤ 1) {G : Finset K} {left right : K → X} {c : ℕ}
    (hV : ∀ k ∈ G, left k ∈ V) (hU : ∀ k ∈ G, right k ∈ U) (distinct : Set.InjOn left G)
    (shared : ∀ k ∈ G, #{k' ∈ G | right k' = right k} ≤ c + 1) :
    #G * (p * p') * (1 - (#G * (p * p') + c * p) / 2) ≤
      ((sample p V).prod (sample p' U)).pr fun z => ∃ k ∈ G, left k ∈ z.1 ∧ right k ∈ z.2 := by
  classical
  refine le_trans ?_ (bonferroni _ G fun k (z : Finset X × Finset X) => left k ∈ z.1 ∧ right k ∈ z.2)
  rw [mul_assoc, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun k hk => ?_
  have pair (k' : K) (hk' : k' ∈ G) :
      (((sample p V).prod (sample p' U)).pr fun z => (left k ∈ z.1 ∧ right k ∈ z.2) ∧ left k' ∈ z.1 ∧ right k' ∈ z.2) ≤
        (if k' = k then p * p' - p ^ 2 * p' else 0) + (if right k' = right k then 1 else 0) * (p ^ 2 * p') +
          (p * p') ^ 2 := by
    rw [Law.pr_congr _ fun _ => and_and_and_comm,
      Law.pr_prod_and _ _ (fun S => left k ∈ S ∧ left k' ∈ S) fun T => right k ∈ T ∧ right k' ∈ T,
      pr_both_mem_sample h0 h1 (hV k hk) (hV k' hk'), pr_both_mem_sample h0' h1' (hU k hk) (hU k' hk')]
    by_cases eq : k' = k
    · simp [eq, sq_nonneg]
    · rw [ite_eq_right eq, ite_eq_right fun h => eq (distinct hk' hk h)]
      split_ifs <;> nlinarith [sq_nonneg (p * p')]
  have pairs := sum_le_sum pair
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hk, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul] at pairs
  have few : (#{k' ∈ G | right k' = right k} : ℝ) * (p ^ 2 * p') ≤ (c + 1) * (p ^ 2 * p') :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast shared k hk) (by positivity)
  rw [Law.pr_prod_and _ _ (left k ∈ ·) (right k ∈ ·), pr_mem_sample h0 h1 (hV k hk), pr_mem_sample h0' h1' (hU k hk)]
  linarith

/-- A Chernoff bound. When a chain survives, two counts rarely exceed their total mean, which is at most `m`, by a tenth. -/
theorem pr_survives_and_exceeds (h0 : 0 ≤ p) (h1 : p ≤ 1) {x y : X} (hx : x ∈ V) (hy : y ∈ U) (P Q : X → Prop)
    [DecidablePred P] [DecidablePred Q] {m : ℝ} (mean : p * (#{v ∈ V | P v} + #{u ∈ U | Q u}) ≤ m) (large : 10 ^ 5 ≤ m) :
    (((sample p V).prod (sample p U)).pr fun z =>
      (x ∈ z.1 ∧ y ∈ z.2) ∧ 11 / 10 * m < #{v ∈ z.1 | P v} + #{u ∈ z.2 | Q u} + 1) ≤ p ^ 2 / 250 := by
  have ht : (0 : ℝ) ≤ 1 / 20 := by norm_num
  have growth : exp (1 / 20) - 1 ≤ 21 / 400 := by linarith [exp_le_one_add_add_sq (x := 1 / 20) (by norm_num)]
  have exponent := mul_le_mul growth mean (by positivity) (by norm_num)
  calc _ ≤ ((sample p V).prod (sample p U)).ex fun z => exp ((1 - 11 / 10 * m) / 20) *
          ((if x ∈ z.1 then exp (1 / 20 * #{v ∈ z.1 | P v}) else 0) *
            if y ∈ z.2 then exp (1 / 20 * #{u ∈ z.2 | Q u}) else 0) := by
        refine Law.pr_le_ex _ (fun z => by split_ifs <;> positivity) fun z h => ?_
        rw [ite_eq_left h.1.1, ite_eq_left h.1.2, ← exp_add, ← exp_add]
        exact one_le_exp (by linarith [h.2])
    _ ≤ exp ((1 - 11 / 10 * m) / 20) * (p * exp (1 / 20 + p * (exp (1 / 20) - 1) * #{v ∈ V | P v}) *
          (p * exp (1 / 20 + p * (exp (1 / 20) - 1) * #{u ∈ U | Q u}))) := by
        rw [Law.ex_const_mul, Law.ex_prod_mul _ _ (fun S => if x ∈ S then exp (1 / 20 * #{v ∈ S | P v}) else 0)
          fun T => if y ∈ T then exp (1 / 20 * #{u ∈ T | Q u}) else 0]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ex_exp_count_le h0 h1 hx ht P) (ex_exp_count_le h0 h1 hy ht Q)
          (Law.ex_nonneg _ _ fun T => by split_ifs <;> positivity) (by positivity)) (exp_pos _).le
    _ ≤ p ^ 2 * exp (-249) := by
        rw [mul_mul_mul_comm p, mul_left_comm, ← exp_add, ← exp_add, ← sq]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (sq_nonneg p)
    _ ≤ p ^ 2 / 250 := by
        rw [exp_neg, ← div_eq_mul_inv]
        gcongr
        linarith [add_one_le_exp 249]

end OneKey.ThreeRounds
