import EarlyWarning.Background.UniqueDecoding

/-!
# Errors seldom repeat or cancel

The paper bounds the probability of a low weight by a union bound. Here the same bound comes from the mean of `4 ^ (-weight)`.
-/

noncomputable section
namespace EarlyWarning.Limit

theorem weight_eq (e : ErrorVector) (i : Position) : hammingNorm e = ((supp e).erase i).card + if e i = 0 then 0 else 1 := by
  rw [← card_supp]
  split_ifs with h
  · rw [Finset.erase_eq_of_notMem fun mem => mem_supp.1 mem h, add_zero]
  · rw [Finset.card_erase_add_one (mem_supp.2 h)]

/-- An error at a new position almost always adds to the weight, and one at an old position almost never takes from it. -/
theorem ex_add_error_at (e : ErrorVector) (i : Position) :
    ((unif 𝔽).ex fun a => (1 / 4) ^ hammingNorm (Pi.single i a + e : ErrorVector)) =
      (if i ∈ supp e then 1 else 1 / 4) * ((1 + 3 / 65521) * (1 / 4) ^ hammingNorm e) := by
  have others (a : 𝔽) : (supp (Pi.single i a + e)).erase i = (supp e).erase i := Finset.ext fun j => by
    simp only [Finset.mem_erase, mem_supp]
    exact and_congr_right fun ne => by rw [Pi.add_apply, Pi.single_eq_of_ne ne, zero_add]
  simp only [weight_eq _ i, others, pow_add, Law.ex_const_mul, Pi.add_apply, Pi.single_eq_same, add_eq_zero_iff_eq_neg, pow_ite,
    mem_supp]
  generalize (1 / 4 : ℝ) ^ ((supp e).erase i).card = rest
  rw [Law.ex_ite, pr_unif_eq, card_field, show (q : ℝ) = 65521 by norm_num [q_eq]]
  by_cases h : e i = 0 <;> simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> ring

theorem ex_quarter_pow_weight_le {v w : ℕ} (hv : v ≤ w) :
    ((χ v).ex fun e => (1 / 4) ^ hammingNorm e) ≤ ((1 + 4 * (w + 1) / 65536) / 4) ^ v := by
  induction v with
  | zero => rw [χ_zero, Law.ex_pure, hammingNorm_zero, pow_zero, pow_zero]
  | succ v ih =>
    rw [χ_succ, Law.ex_bind, pow_succ']
    refine (Law.ex_comm _ (χ v) _).trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)))
    rw [← Law.ex_const_mul]
    refine Law.ex_mono_support _ fun e he => ((ex_unif_pair _).trans (Law.ex_congr _ (ex_add_error_at e))).trans_le ?_
    have light : (hammingNorm e : ℝ) ≤ w := Nat.cast_le.2 ((hammingNorm_le_of_mem_support he).trans (by omega))
    rw [Law.ex_mul_const, Law.ex_ite, pr_unif_mem, card_supp, card_position, ← mul_assoc]
    generalize hammingNorm e = weight at light ⊢
    exact mul_le_mul_of_nonneg_right (by norm_num only; linarith [(w.cast_nonneg : (0 : ℝ) ≤ w)]) (by positivity)

/-- Each error beyond the `G`-th at least halves the probability of a weight of at most `G`. -/
theorem pr_light_le {G v : ℕ} (hG : G ≤ 60) (hv : v ≤ t) : ((χ v).pr fun e => hammingNorm e ≤ G) ≤ 2 ^ G / 2 ^ v := by
  rcases le_or_gt v G with few | many
  · exact (Law.pr_le_one _ _).trans ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two few))
  have bound (w d : ℕ) (hw : v ≤ w) (hd : G + d ≤ v) (small : (1 + 4 * (w + 1) / 65536 : ℝ) ^ w ≤ 2 ^ d) :
      ((χ v).pr fun e => hammingNorm e ≤ G) ≤ 2 ^ G / 2 ^ v :=
    calc _ ≤ ((χ v).ex fun e => (1 / 4) ^ hammingNorm e) / (1 / 4) ^ G :=
          (Law.pr_mono _ fun e h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans
            (Law.pr_ge_le _ (fun _ => pow_nonneg (by norm_num) _) (by positivity))
      _ ≤ 2 ^ d / 4 ^ v / (1 / 4) ^ G := by
        grw [ex_quarter_pow_weight_le hw, div_pow, pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hw, small]
      _ = 2 ^ G / 2 ^ v * (2 ^ (G + d) / 2 ^ v) := by
        rw [one_div_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow, pow_add]
        field_simp
      _ ≤ 2 ^ G / 2 ^ v := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (pow_le_pow_right₀ one_le_two hd))
  by_cases h : v ≤ 80
  · exact bound 80 1 h many (by numerical)
  · exact bound 384 20 (t_eq ▸ hv) (by omega) (by numerical)

end EarlyWarning.Limit
