import MirrorTheory.RandomSets.Disjoint
/-!
# Avoiding one more event in each step (Theorem 6.3)

The greedy process adds the excluded positions to those that it avoids. This has two costs. Fewer positions are free, and the
ones that remain may leave a smaller surplus for the later sets. The second cost is small by the effect of one point.
-/
noncomputable section
open Finset Real

namespace MirrorTheory

/-- The two costs of removing an event `E` of probability at most `d` from the free positions `A`. The function `f` is within
`r` of a constant. -/
theorem cost_of_avoiding {X : Type} (ν : Law X) (A E : X → Prop) [DecidablePred A] [DecidablePred E] {f : X → ℝ} {c r t d : ℝ}
    (likely : 3 / 4 ≤ ν.pr A) (rare : ν.pr E ≤ d) (hd : d ≤ 1 / 2) (near : ∀ x ∈ ν.support, |f x - c| ≤ r)
    (ht : 0 ≤ t) (spread : 2 * r ≤ ν.pr A * (3 * t)) :
    exp (-(3 * (d * (1 + t)))) * (ν.pr A * exp ((ν.cond A).ex f)) ≤ ν.ex fun x => if A x ∧ ¬E x then exp (f x) else 0 := by
  have d_nonneg : 0 ≤ d := (ν.pr_nonneg E).trans rare
  have split := ν.pr_and_add_pr_and_not A E
  have removed : (ν.pr fun x => A x ∧ E x) ≤ d := (ν.pr_mono fun _ => And.right).trans rare
  have fewer_positions : ν.pr A * exp (-(3 * d)) ≤ ν.pr fun x => A x ∧ ¬E x := by
    have grows : (1 + 3 * d / 2) ^ 2 ≤ exp (3 * d) :=
      (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (add_one_le_exp _)) 2).trans_eq
        (by rw [sq, ← exp_add, add_halves])
    have : exp (-(3 * d)) ≤ 1 - 4 * d / 3 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [mul_le_mul_of_nonneg_left grows (by linarith : 0 ≤ 1 - 4 * d / 3), mul_le_mul_of_nonneg_left hd d_nonneg,
        mul_le_mul_of_nonneg_left hd (sq_nonneg d)]
    linarith [mul_le_mul_of_nonneg_left this (ν.pr_nonneg A), mul_le_mul_of_nonneg_left likely d_nonneg]
  have smaller_surplus : (ν.cond A).ex f ≤ (ν.cond fun x => A x ∧ ¬E x).ex f + 3 * t * d := by
    have mixture : ν.pr A * (ν.cond A).ex f = (ν.pr fun x => A x ∧ E x) * (ν.cond fun x => A x ∧ E x).ex f +
        (ν.pr fun x => A x ∧ ¬E x) * (ν.cond fun x => A x ∧ ¬E x).ex f := by
      simp only [Law.pr_mul_ex_cond, ← Law.ex_add]
      exact ν.ex_congr fun x => by by_cases h : E x <;> simp [h]
    have high : (ν.cond fun x => A x ∧ E x).ex f ≤ c + r :=
      Law.ex_le_const_support _ fun x hx => by linarith [(abs_le.1 (near x (Law.support_cond_subset _ _ hx))).2]
    have low : c - r ≤ (ν.cond fun x => A x ∧ ¬E x).ex f :=
      Law.const_le_ex_support _ fun x hx => by linarith [(abs_le.1 (near x (Law.support_cond_subset _ _ hx))).1]
    have gap : (ν.cond fun x => A x ∧ E x).ex f - (ν.cond fun x => A x ∧ ¬E x).ex f ≤ ν.pr A * (3 * t) := by linarith
    rw [eq_sub_of_add_eq' split] at mixture
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < ν.pr A)
    linarith [mul_le_mul gap removed (ν.pr_nonneg _) (mul_nonneg (ν.pr_nonneg A) (by positivity))]
  calc _ = ν.pr A * exp (-(3 * d)) * exp ((ν.cond A).ex f - 3 * t * d) := by
        rw [mul_left_comm, mul_assoc _ (exp _), ← exp_add, ← exp_add]; congr 2; ring
    _ ≤ (ν.pr fun x => A x ∧ ¬E x) * exp ((ν.cond fun x => A x ∧ ¬E x).ex f) :=
        mul_le_mul fewer_positions (exp_le_exp.2 (by linarith)) (exp_pos _).le (ν.pr_nonneg _)
    _ ≤ _ := pr_mul_exp_le _ _ _

/-- One step of the process that also avoids the event `E`. -/
theorem RandomSets.Hypotheses.avoiding_step {H Ω C X : Type} [Group H] [Fintype H] [MulAction H Ω] [Fintype Ω] [DecidableEq Ω]
    [Fintype C] [DecidableEq C] {R : RandomSets Ω C} (h : R.Hypotheses H) (small : R.s ≤ 1 / 8) {j : ℕ} (hj : j ≤ R.k')
    {U : Finset Ω} (hU : R.Fills j U) (sparse : 4 * #U ≤ R.N) {ν : Law X} {B : X → Finset Ω} (hB : ν.map B = R.μ j)
    {E : X → Prop} [DecidablePred E] {d : ℝ} (rare : ν.pr E ≤ d) (hd : d ≤ 1 / 2) :
    exp (-(3 * (d * (1 + R.n j * (∑ i ∈ Icc 1 R.k, (R.n i : ℝ)) / R.N)))) * R.b j * exp ((h.greedy small).surplus j U) ≤
      ν.ex fun x => if Disjoint (B x) U ∧ ¬E x then exp ((h.greedy small).surplus (j + 1) (U ∪ B x)) else 0 := by
  have reach : 0 ≤ R.n j * (∑ i ∈ Icc 1 R.k, (R.n i : ℝ)) / R.N := by rw [← Nat.cast_sum]; positivity
  rw [mul_assoc, h.surplus_step small hj hU, ← hB, Law.cond_map, Law.pr_map, Law.ex_map]
  obtain large | single := le_or_gt j R.k
  · have likely := (h.greedy small).free_ge large hU.card_eq.le
    rw [h.greedy_free small hU, ← hB, Law.pr_map] at likely
    refine cost_of_avoiding ν _ E (r := 1.16 * (16 / 15) * (R.n j * (∑ i ∈ Icc 1 R.k, (R.n i : ℝ)) / R.N)) (by linarith) rare hd
      (fun x hx => (h.greedy small).surplus_near hU.card_eq.le ?_) reach (by linarith [mul_le_mul_of_nonneg_right likely reach])
    exact RandomSets.card_eq_sum_counts (h.count_eq j hj _ (hB ▸ Law.mem_support_map.2 ⟨x, hx, rfl⟩))
  · -- After the large sets the surplus is zero, so only the first cost arises.
    have likely := le_pr_disjoint (h.symmetric_point_le hj) U
    rw [R.symmetric_of_pos (by omega), h.single j (mem_Ioc.2 ⟨single, hj⟩), ← hB, Law.pr_map, Nat.cast_one, mul_one_div] at likely
    have : (#U : ℝ) / R.N ≤ 1 / 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.2 h.N_pos)]
      linarith [show 4 * (#U : ℝ) ≤ R.N by exact_mod_cast sparse]
    exact cost_of_avoiding ν _ E (c := 0) (r := 0) (by linarith) rare hd
      (fun x _ => by simp [(h.greedy small).surplus_end (Nat.lt_succ_of_lt single)]) reach
      (by linarith [mul_nonneg (ν.pr_nonneg fun x => Disjoint (B x) U) reach])

theorem random_sets_avoiding_events : RandomSetsAvoidingEvents := by
  intro H Ω C _ _ _ _ _ _ _ R h small sparse X ν B E d hB adapted rare hd p'
  classical
  refine le_trans ?_ (le_pr_success ν B E adapted (start := (RandomSets.fills_zero (R := R)).2 rfl)
    (next := fun j _ hU x hx => hU.union (h.count_eq j j.is_le _ (hB j ▸ Law.mem_support_map.2 ⟨x, hx, rfl⟩)))
    (Φ := fun j U => exp ((h.greedy small).surplus j U))
    (finish := fun U => by rw [Greedy.surplus_end _ (Nat.lt_succ_of_le h.k_le), exp_zero])
    (c := fun j => exp (-(3 * (d j * (1 + R.n j * p' / R.N)))) * R.b j)
    (nonneg := fun j => mul_nonneg (exp_pos _).le (h.b_nonneg j.is_le))
    (step := fun j ω U hU => h.avoiding_step small j.is_le hU ?_ (hB j) (rare j ω) (hd j)))
  · rw [prod_mul_distrib, ← exp_sum, ← mul_assoc, ← exp_add, ← R.prod_b, sum_neg_distrib, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [h.surplus_start small]))
      (prod_nonneg fun j _ => h.b_nonneg j.is_le)
  · rw [hU.card_eq]
    exact (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (range_mono j.2.le))).trans sparse

end MirrorTheory
