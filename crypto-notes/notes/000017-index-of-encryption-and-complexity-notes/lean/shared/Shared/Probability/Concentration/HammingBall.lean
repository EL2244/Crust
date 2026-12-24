import Shared.Probability.Concentration.Binomial

/-! # Binomial coefficients and Hamming balls, in terms of binary entropy -/

noncomputable section

open Real Finset

variable {ι : Type*} {p : ℝ} {n k : ℕ}

/-- The probability of a string of weight `k`, against that of a typical string. -/
theorem pow_mul_one_sub_pow_mul_two_rpow (h0 : 0 < p) (h1 : p < 1) (hk : k ≤ n) :
    p ^ k * (1 - p) ^ (n - k) * 2 ^ (n * binaryEntropy p) = exp ((n * p - k) * (log (1 - p) - log p)) := by
  have two : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [← rpow_natCast, ← rpow_natCast, rpow_def_of_pos h0, rpow_def_of_pos (sub_pos.2 h1), rpow_def_of_pos two_pos,
    ← exp_add, ← exp_add, Nat.cast_sub hk, binaryEntropy, logb, logb]
  refine congrArg exp ?_
  field_simp
  ring

theorem typical_mass_mul_two_rpow (hk : k ≤ n) :
    ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) * 2 ^ (n * binaryEntropy (k / n)) = 1 := by
  rcases k.eq_zero_or_pos with rfl | pos
  · simp [binaryEntropy, logb]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (pos.trans_le hk)
  rcases hk.eq_or_lt with rfl | lt
  · simp [binaryEntropy, logb, div_self hn.ne']
  rw [pow_mul_one_sub_pow_mul_two_rpow (div_pos (Nat.cast_pos.2 pos) hn) ((div_lt_one hn).2 (Nat.cast_lt.2 lt)) hk,
    mul_div_cancel₀ _ hn.ne', sub_self, zero_mul, exp_zero]

/-- **The volume of a Hamming ball** of relative radius at most `p ≤ 1/2`. -/
theorem sum_choose_le_two_rpow_binaryEntropy (h0 : 0 ≤ p) (half : p ≤ 1 / 2) (hk : k ≤ n * p) :
    ∑ i ∈ range (k + 1), (n.choose i : ℝ) ≤ 2 ^ (n * binaryEntropy p) := by
  rcases h0.eq_or_lt with rfl | pos
  · obtain rfl : k = 0 := by simpa using hk
    simp [binaryEntropy, logb]
  have h1 : p < 1 := by linarith
  have kn : k ≤ n := Nat.cast_le.1 (hk.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) h1.le))
  refine le_trans ?_ (mul_le_of_le_one_left (rpow_nonneg zero_le_two _) ((binomial n p).pr_le_one (· ∈ range (k + 1))))
  rw [Law.pr_mem, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi := Nat.le_of_lt_succ (mem_range.1 hi)
  rw [mass_binomial h0 h1.le, mul_assoc, pow_mul_one_sub_pow_mul_two_rpow pos h1 (hi.trans kn)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (mul_nonneg (sub_nonneg.2 ((Nat.cast_le.2 hi).trans hk))
    (sub_nonneg.2 (log_le_log pos (by linarith)))))

theorem choose_eq_mass_mul_two_rpow (hk : k ≤ n) :
    (n.choose k : ℝ) = (binomial n (k / n)).mass k * 2 ^ (n * binaryEntropy (k / n)) := by
  rw [mass_binomial (by positivity) (div_le_one_of_le₀ (Nat.cast_le.2 hk) (Nat.cast_nonneg n)), mul_assoc,
    typical_mass_mul_two_rpow hk, mul_one]
theorem choose_le_two_rpow_binaryEntropy (hk : k ≤ n) : (n.choose k : ℝ) ≤ 2 ^ (n * binaryEntropy (k / n)) :=
  (choose_eq_mass_mul_two_rpow hk).trans_le (mul_le_of_le_one_left (rpow_nonneg zero_le_two _) (Law.mass_le_one _ _))

/-- When the mean of a binomial law is an integer, it is the most likely value. -/
theorem mass_binomial_le_mass_mean (hk : k ≤ n) (j : ℕ) : (binomial n (k / n)).mass j ≤ (binomial n (k / n)).mass k := by
  rcases lt_or_ge n j with hj | hj
  · exact (Law.mass_eq_zero fun h => not_le.2 hj (le_of_mem_support_binomial h)).trans_le (Law.mass_nonneg _ _)
  rcases n.eq_zero_or_pos with rfl | pos
  · rw [show j = k by omega]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have peak (k j : ℕ) : (k : ℝ) ^ j / j.factorial ≤ (k : ℝ) ^ k / k.factorial := by
    have next (i : ℕ) : (k : ℝ) ^ (i + 1) / (i + 1).factorial = (k : ℝ) ^ i / i.factorial * (k / (i + 1 : ℕ)) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((i + 1 : ℕ) : ℝ), div_mul_div_comm]
    rcases le_total k j with h | h
    · induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j h ih =>
        exact ((next j).trans_le (mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)))).trans ih
    · suffices ∀ i, j ≤ i → i ≤ k → (k : ℝ) ^ j / j.factorial ≤ (k : ℝ) ^ i / i.factorial from this k h le_rfl
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih =>
        exact fun le => (ih (by omega)).trans ((le_mul_of_one_le_right (by positivity)
          ((one_le_div (Nat.cast_pos.2 i.succ_pos)).2 (Nat.cast_le.2 le))).trans_eq (next i).symm)
  have form {j : ℕ} (hj : j ≤ n) : (binomial n (k / n)).mass j =
      n.factorial / (n : ℝ) ^ n * ((k : ℝ) ^ j / j.factorial * (((n - k : ℕ) : ℝ) ^ (n - j) / (n - j).factorial)) := by
    rw [mass_binomial (by positivity) ((div_le_one hn).2 (Nat.cast_le.2 hk)), Nat.cast_choose ℝ hj, one_sub_div hn.ne',
      ← Nat.cast_sub hk, ← pow_mul_pow_sub (n : ℝ) hj, div_pow, div_pow]
    simp only [div_mul_div_comm]
    exact congrArg _ (mul_comm _ _)
  rw [form hj, form hk]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (peak _ _) (peak _ _) (by positivity) (by positivity)) (by positivity)

theorem inv_le_mass_binomial_mean (hk : k ≤ n) : ((n : ℝ) + 1)⁻¹ ≤ (binomial n (k / n)).mass k := by
  have := sum_le_card_nsmul (range (n + 1)) _ _ fun j _ => mass_binomial_le_mass_mean hk j
  rw [Law.sum_mass_of_subset _ fun j hj => mem_range.2 (Nat.lt_succ_of_le (le_of_mem_support_binomial hj)), card_range,
    nsmul_eq_mul, Nat.cast_succ] at this
  rwa [← one_div, div_le_iff₀' (by positivity)]
theorem two_rpow_binaryEntropy_div_le_choose (hk : k ≤ n) : 2 ^ (n * binaryEntropy (k / n)) / (n + 1) ≤ (n.choose k : ℝ) := by
  rw [choose_eq_mass_mul_two_rpow hk, div_eq_inv_mul _ ((n : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right (inv_le_mass_binomial_mean hk) (rpow_nonneg zero_le_two _)

/-- The number of sets of relative size at most `p ≤ 1/2`. -/
theorem card_small_subsets_le [Fintype ι] (h0 : 0 ≤ p) (half : p ≤ 1 / 2) (F : Finset (Finset ι))
    (h : ∀ S ∈ F, #S ≤ Fintype.card ι * p) : (#F : ℝ) ≤ 2 ^ (Fintype.card ι * binaryEntropy p) := by
  classical
  refine le_trans ?_ (sum_choose_le_two_rpow_binaryEntropy h0 half (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h0)))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (card_le_card fun S hS => ?_).trans ((card_biUnion_le (t := fun i => powersetCard i (univ : Finset ι))).trans_eq
    (sum_congr rfl fun i _ => card_powersetCard i _))
  exact mem_biUnion.2 ⟨#S, mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (h S hS))), mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
/-- The number of binary words within relative distance `p ≤ 1/2` of a given word. -/
theorem card_hammingBall_le_two_rpow [Fintype ι] (h0 : 0 ≤ p) (half : p ≤ 1 / 2) (c : ι → ZMod 2) (F : Finset (ι → ZMod 2))
    (h : ∀ x ∈ F, hammingDist x c ≤ Fintype.card ι * p) : (#F : ℝ) ≤ 2 ^ (Fintype.card ι * binaryEntropy p) := by
  have inj : Function.Injective fun x : ι → ZMod 2 => univ.filter fun i => x i ≠ c i := fun x y e => funext fun i =>
    (by decide : ∀ a b c : ZMod 2, (a ≠ c ↔ b ≠ c) → a = b) _ _ (c i) (by simpa using Finset.ext_iff.1 e i)
  rw [← card_map ⟨_, inj⟩]
  refine card_small_subsets_le h0 half _ fun S hS => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hS
  exact h x hx
