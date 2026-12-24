import ShortCollisions.MerkleDamgard.Typical
import Shared.LinearAlgebra.Logb

/-!
# What many runs share is seen early

Given the function, the salts of the offline runs are independent, even if we condition on all the runs winning. So an edge or a
vertex is unlikely to be missed by the first runs and then met by many later ones. This replaces the paper's use of exchangeability.
-/

noncomputable section
namespace ShortCollisions.MD
open Real Fintype

variable {V Block C α : Type} {S T : ℕ} {c : ℝ}

theorem count_first_runs {r : ℕ} (le : r ≤ S) : (count fun ρ : Fin S => ρ < r) = r := by
  rw [count_eq_card, Fin.card_filter_val_lt, min_eq_right le]

/-- Whatever the probability of an item, it is unlikely that the first `r'` independent runs miss it and that `c r / (r' + 1)` of the
first `r` have it. -/
theorem pr_missed_then_met_le (μ : Law C) (has : C → Prop) {r' r : ℕ} (pos : 1 ≤ r') (le : r' ≤ r) (hr : r ≤ S) :
    ((μ.iid (Fin S)).pr fun a => (∀ ρ : Fin S, ρ < r' → ¬has (a ρ)) ∧
      c * r ≤ (r' + 1) * count fun ρ : Fin S => ρ < r ∧ has (a ρ)) ≤ exp (-(c / 4)) := by
  have r'_pos : (1 : ℝ) ≤ r' := Nat.one_le_cast.2 pos
  have r_pos : (0 : ℝ) < r := Nat.cast_pos.2 (pos.trans le)
  obtain ⟨x, x0, x1, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x * r = r' :=
    ⟨r' / r, by positivity, (div_le_one r_pos).2 (Nat.cast_le.2 le), div_mul_cancel₀ _ r_pos.ne'⟩
  -- A gambler loses everything if an early run has the item, and gains a factor `1 + x` for each later run that has it.
  let odds (ρ : Fin S) : ℝ := if ρ < r' then -1 else x * ind (ρ < r)
  let factor (ρ : Fin S) (a : C) : ℝ := 1 + odds ρ * ind (has a)
  have nonneg (ρ a) : 0 ≤ factor ρ a := by
    have := mul_nonneg (mul_nonneg x0 (ind_nonneg (ρ < r))) (ind_nonneg (has a))
    simp only [factor, odds]; split_ifs <;> linarith [ind_le_one (has a)]
  have fair : ((μ.iid (Fin S)).ex fun a => ∏ ρ, factor ρ (a ρ)) ≤ 1 := by
    rw [Law.ex_pi_prod (fun _ => μ) factor]
    calc ∏ ρ, μ.ex (factor ρ) ≤ ∏ ρ : Fin S, exp ((x * ind (ρ < r) - ind (ρ < r')) * μ.pr has) :=
          Finset.prod_le_prod₀ (fun ρ _ => μ.ex_nonneg _ (nonneg ρ)) fun ρ _ => by
            have : odds ρ ≤ x * ind (ρ < r) - ind (ρ < r') := by
              by_cases h : ρ < r' <;> simp [odds, h, mul_nonneg x0 (ind_nonneg _)]
            simp only [factor, Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_ind]
            exact le_trans (by linarith [mul_le_mul_of_nonneg_right this (μ.pr_nonneg has)]) (add_one_le_exp _)
      _ = 1 := by
          rw [← exp_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← count, ← count, count_first_runs hr,
            count_first_runs (le.trans hr), hx, sub_self, zero_mul, exp_zero]
  refine (Law.pr_le_ex _ (φ := fun a => exp (-(c / 4)) * ∏ ρ, factor ρ (a ρ))
    (fun a => mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ => nonneg _ _)) fun a ⟨missed, met⟩ => ?_).trans
    ((Law.ex_const_mul _ _ _).le.trans (mul_le_of_le_one_right (exp_pos _).le fair))
  -- The bets do not favour him, and yet on our event he multiplies his capital by `exp (c / 4)`.
  have rich : exp (x / 2 * count fun ρ : Fin S => ρ < r ∧ has (a ρ)) ≤ ∏ ρ, factor ρ (a ρ) := by
    rw [count, Finset.mul_sum, exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun ρ _ => ?_
    by_cases h : has (a ρ)
    · have late : ¬ρ < r' := fun lt => missed ρ lt h
      by_cases lt : ρ < r <;> simp [factor, odds, late, lt, h, exp_half_le_one_add x0 (by linarith)]
    · simp [factor, h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left rich (exp_pos _).le)
  have n0 := count_nonneg fun ρ : Fin S => ρ < r ∧ has (a ρ)
  generalize (count fun ρ : Fin S => ρ < r ∧ has (a ρ)) = n at met n0
  have : c ≤ 2 * x * n := le_of_mul_le_mul_right (by nlinarith) r_pos
  rw [← exp_add]
  exact one_le_exp (by linarith)

/-- The union bound over `r'` and `r`. -/
theorem pr_not_seenEarly_le (μ : Law C) (has : C → Prop) (hc : 1 ≤ c) :
    ((μ.iid (Fin S)).pr fun a => ¬SeenEarly c fun ρ => has (a ρ)) ≤ S ^ 2 * exp (-(c / 4)) := by
  let pairs := (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter fun p => p.1 ≤ p.2
  have mem (p : ℕ × ℕ) : p ∈ pairs ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S := by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
  refine (Law.pr_mono _ fun a late => ?_).trans ((Law.pr_exists_mem_le_card_mul _ pairs fun p hp =>
    pr_missed_then_met_le (c := c) μ has ((mem p).1 hp).1 ((mem p).1 hp).2.1 ((mem p).1 hp).2.2).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le))
  · simp only [SeenEarly, not_forall, not_le] at late
    obtain ⟨r', r, hr, missed, met⟩ := late
    have large : (r : ℝ) ≤ c * r := le_mul_of_one_le_left r.cast_nonneg hc
    refine ⟨(r', r), (mem _).2 ⟨Nat.pos_of_ne_zero ?_, not_lt.1 fun lt => ?_, hr⟩, missed, met.le⟩
    · rintro (rfl : r' = 0)
      have := (count_mono (p := fun ρ : Fin S => ρ < r ∧ has (a ρ)) fun _ h => h.1).trans (count_first_runs hr).le
      rw [Nat.cast_zero] at met
      linarith
    · rw [count_eq_zero fun ρ h => missed ρ (h.1.trans lt) h.2] at met
      linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]
  · exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [sq])

/-- **The offline graph is almost always light**, for every function and every law of the salts. -/
theorem pr_not_light_le [Fintype V] [Fintype Block] (large : 16 ≤ card V) (hS : S ≤ card V) (blocks : card Block ≤ card V ^ 2)
    (μ : Law C) (run : C → Strategy (V × Block) V α) (H : V × Block → V) :
    ((μ.iid (Fin S)).pr fun a => ¬Light (fun ρ => run (a ρ)) T H) ≤ (card V : ℝ)⁻¹ / 4 := by
  have N16 : (16 : ℝ) ≤ card V := by exact_mod_cast large
  have blocks' : (card Block : ℝ) ≤ card V ^ 2 := by exact_mod_cast blocks
  have pos : (0 : ℝ) < card V := by linarith
  have lg1 : 1 ≤ lg (card V) := one_le_logb one_lt_two (by linarith)
  have tiny : exp (-(20 * lg (card V) / 4)) ≤ ((card V : ℝ) ^ 7)⁻¹ := by
    rw [← exp_log (pow_pos pos 7), ← exp_neg, exp_le_exp, log_pow, ← logb_mul_log one_lt_two]
    push_cast
    nlinarith only [log_two_lt_d9, lg1]
  have one (has : C → Prop) : ((μ.iid (Fin S)).pr fun a => ¬SeenEarly (20 * lg (card V)) fun ρ => has (a ρ)) ≤
      (card V : ℝ) ^ 2 * ((card V : ℝ) ^ 7)⁻¹ := (pr_not_seenEarly_le μ has (by linarith)).trans (by gcongr)
  -- Add up over the at most `N³` edges and the `N` vertices.
  refine (Law.pr_le_add _ fun a h => ?_).trans ((add_le_add
    (Law.pr_exists_le_card_mul_const _ fun x => one fun a => (run a).Asks H T x)
    (Law.pr_exists_le_card_mul_const _ fun v => one fun a => ∃ x, (run a).Asks H T x ∧ (x.1 = v ∨ H x = v))).trans ?_)
  · exact (not_and_or.1 h).imp not_forall.1 not_forall.1
  · rw [← add_mul, card_prod, Nat.cast_mul]
    calc _ ≤ (card V * (card V : ℝ) ^ 2 + card V) * ((card V : ℝ) ^ 2 * ((card V : ℝ) ^ 7)⁻¹) := by gcongr
      _ = (card V : ℝ)⁻¹ / 4 * (4 * ((card V : ℝ) ^ 2 + 1) / (card V : ℝ) ^ 3) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by nlinarith [mul_pos pos pos]))

/-- A bound that holds for independent samples from every law holds given that all the samples win. -/
theorem pr_all_and_le [Finite C] [Nonempty C] (hS : 1 ≤ S) (wins : C → Prop) {bad : (Fin S → C) → Prop} {δ : ℝ}
    (rare : ∀ μ : Law C, (μ.iid (Fin S)).pr bad ≤ δ) :
    ((unif (Fin S → C)).pr fun a => (∀ ρ, wins (a ρ)) ∧ bad a) ≤ δ * (unif C).pr wins ^ S := by
  rw [← Law.pr_mul_pr_cond, pr_unif_forall, card_fin, mul_comm]
  rcases ((unif C).pr_nonneg wins).eq_or_lt with zero | pos
  · simp [← zero, zero_pow (Nat.one_le_iff_ne_zero.1 hS)]
  · rw [unif_fun, Law.pi_cond (E := fun _ => wins) fun _ => pos]
    exact mul_le_mul_of_nonneg_right (rare _) (by positivity)

end ShortCollisions.MD
