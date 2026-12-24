import RandomFrege.RandomFormulas
/-!
# Two remarks

The introduction explains why the classical method of restrictions cannot be used, and the front page says how many
clauses (Degree) allows. The theorems do not depend on either remark.
-/
namespace RandomFrege
open Finset Filter Topology Real ProofSystems ProofSystems.RandomCNF

/-! ## Every drastic restriction violates a clause

A restriction leaves the variables in a set `free` alone, and fixes the others to their values in an assignment `x`. -/

section
variable {n k m : ℕ} (hk : k ≤ n) (free : Finset (Fin n)) (x : Fin n → Bool)
include hk

/-- A random clause probably lies among the fixed variables, and then it is violated with probability `2⁻ᵏ`. -/
theorem le_clauseProb_violated :
    (1 - #free * (k / n : ℝ)) * (1 / 2) ^ k ≤ clauseProb n k fun C => Disjoint C.vars free ∧ ¬ C.Holds x := by
  have := nonempty_properClause hk
  have avoids (c : ProperClause n k) : Disjoint (Clause.vars (List.ofFn c.1)) free ↔ ∀ i, (c.1 i).1 ∉ free := by
    simp [Finset.disjoint_left, Clause.vars]
  have fixed := clauseProb_eq (k := k) (fun _ => univ) 2 freeᶜ (fun _ _ => rfl) (A := fun C => Disjoint C.vars free)
    fun c => by simp [avoids]
  have meets : clauseProb n k (fun C => ¬ Disjoint C.vars free) ≤ #free * (k / n : ℝ) := by
    rw [clauseProb_eq_pr_unif]
    refine (Law.pr_mono _ fun c => ?_).trans (Law.pr_exists_mem_le_card_mul _ free fun v _ =>
      (pr_contains_le (k := k) {v}).trans_eq (pow_one _))
    simp [avoids, drawnVars]
  rw [clauseProb_not hk, fixed] at meets
  rw [clauseProb_eq (fun v => {!x v}) 1 freeᶜ (fun _ _ => card_singleton _) fun c => ?_, Nat.cast_one]
  · gcongr
    norm_num at meets
    linarith
  · simp [-Prod.forall, -Prod.exists, avoids, Clause.Holds, forall_and, Bool.eq_not, eq_comm]

theorem prob_none_violated_le (pos : 0 < n) (hm : 2 ^ k * n ≤ m) :
    prob n k m (fun Φ => ∀ C ∈ Φ, ¬ (Disjoint C.vars free ∧ ¬ C.Holds x)) ≤ exp (k * #free - n) := by
  have one := le_clauseProb_violated hk free x
  have rest := clauseProb_not hk fun C => Disjoint C.vars free ∧ ¬ C.Holds x
  set p := clauseProb n k fun C => Disjoint C.vars free ∧ ¬ C.Holds x
  have many : n - k * #free ≤ m * p :=
    calc _ = 2 ^ k * n * ((1 - #free * (k / n : ℝ)) * (1 / 2) ^ k) := by rw [one_div_pow]; field_simp
      _ ≤ 2 ^ k * n * p := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) clauseProb_nonneg
  rw [prob_forall_mem]
  calc _ ≤ exp (-p) ^ m := pow_le_pow_left₀ clauseProb_nonneg (rest.trans_le (one_sub_le_exp_neg p)) m
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith

end

/-- **Restrictions are too drastic.** With probability `1 - o(1)`, a random `k`-CNF with at least `2ᵏ n` clauses has a
violated clause under every restriction that leaves at most `n / (50 k)` variables free. -/
theorem every_restriction_violates {k m : ℕ → ℕ} (h : ∀ᶠ n in atTop, 0 < k n ∧ k n ≤ n ∧ 2 ^ k n * n ≤ m n) :
    Tendsto (fun n => prob n (k n) (m n) fun Φ => ∀ (free : Finset (Fin n)) (x : Fin n → Bool),
      50 * k n * #free ≤ n → ∃ C ∈ Φ, Disjoint C.vars free ∧ ¬ C.Holds x) atTop (𝓝 1) := by
  have rate : (exp (-3) + 1) * (2 * exp (-(23 / 25))) < 1 := by
    have : 8 ≤ exp 3 := le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
    have : 7 / 3 ≤ exp (23 / 25) := le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
    calc _ ≤ (8⁻¹ + 1) * (2 * (7 / 3 : ℝ)⁻¹) := by rw [exp_neg, exp_neg]; gcongr
      _ < 1 := by norm_num
  refine tendsto_one_of_prob_not_le (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) rate)
    (h.mono fun n ⟨pos, hk, hm⟩ => ⟨hk, ?_⟩)
  -- A union bound over the restrictions, in which each free variable is made to pay a factor of `e⁻³`.
  calc _ ≤ ∑ ρ : Finset (Fin n) × (Fin n → Bool), prob n (k n) (m n) fun Φ =>
          50 * k n * #ρ.1 ≤ n ∧ ∀ C ∈ Φ, ¬ (Disjoint C.vars ρ.1 ∧ ¬ C.Holds ρ.2) :=
        prob_le_sum _ _ fun ω fails => by simpa using fails
    _ ≤ ∑ ρ : Finset (Fin n) × (Fin n → Bool), exp (-3) ^ #ρ.1 * exp (-(23 / 25)) ^ n := by
        refine sum_le_sum fun ⟨free, x⟩ _ => ?_
        by_cases few : 50 * k n * #free ≤ n
        · refine (prob_mono fun _ => And.right).trans ((prob_none_violated_le hk free x (pos.trans_le hk) hm).trans ?_)
          rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
          have few : (50 * k n * #free : ℝ) ≤ n := by exact_mod_cast few
          have wide : (#free : ℝ) ≤ k n * #free := by exact_mod_cast Nat.le_mul_of_pos_left _ pos
          linarith
        · exact (prob_eq_zero fun _ h => few h.1).trans_le (by positivity)
    _ = _ := by
        rw [mul_pow, mul_pow, ← Fin.sum_pow_mul_eq_add_pow, Fintype.sum_prod_type, sum_mul]
        exact sum_congr rfl fun free _ => by simp [mul_left_comm]

/-! ## The number of clauses -/

/-- (Degree) allows at most `n Δ / k` distinct clauses on `n` variables. With `k = log n` and `Δ = 2ᵏ logᶜ n`, that is
little more than `n²`. -/
theorem card_clauses_le {Φ : CNF ℕ} {k : ℕ} {Δ : ℝ} (width : Width Φ k) (degree : Degree Φ Δ) :
    #Φ.toFinset * k ≤ #Φ.vars * Δ := by
  simp only [← nsmul_eq_mul]
  refine card_nsmul_le_card_nsmul (fun (C : Clause ℕ) v => v ∈ C.vars) (fun C hC => ?_) fun v _ => degree v
  rw [← (width C (List.mem_toFinset.1 hC)).2]
  exact Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2 ⟨mem_biUnion.2 ⟨C, hC, hv⟩, hv⟩)

end RandomFrege
