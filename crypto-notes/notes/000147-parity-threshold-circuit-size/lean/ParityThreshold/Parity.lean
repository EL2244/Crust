import ParityThreshold.Parity.Counting
import ParityThreshold.Parity.Depth
import ParityThreshold.Parity.Layers

/-!
# Parity, from above and from below (Section 4)

The widths of the layers of a circuit for parity have a large product, and so a large sum. The counting circuit shows that
this bound is tight up to logarithms.
-/

namespace ParityThreshold

open Finset Real Complexity

variable {n s d : ℕ}

/-- The inequality of arithmetic and geometric means. If the mean is at least `3`, there is room to round the small factors
up to `1`, since `T exp (y / T - 1)` is at least both `y` and `1`. -/
theorem prod_max_one_le {e : ℕ} {y : ℕ → ℝ} {T : ℝ} (nonneg : ∀ j, 0 ≤ y j) (large : 3 ≤ T)
    (mean : ∑ j ∈ range e, y j ≤ e * T) : ∏ j ∈ range e, max 1 (y j) ≤ T ^ e := by
  have pos : 0 < T := by linarith
  have tangent (j) : max 1 (y j) ≤ T * exp (y j / T - 1) := by
    refine max_le ?_ ((div_le_iff₀' pos).1 (by linarith [add_one_le_exp (y j / T - 1)]))
    calc 1 ≤ 3 * exp (-1) := by linarith [exp_neg_one_gt_d9]
      _ ≤ _ := mul_le_mul large (exp_le_exp.2 (by linarith [div_nonneg (nonneg j) pos.le])) (exp_pos _).le pos.le
  calc _ ≤ ∏ j ∈ range e, T * exp (y j / T - 1) := prod_le_prod₀ (fun _ _ => le_max_of_le_left zero_le_one) fun j _ => tangent j
    _ = T ^ e * exp ((∑ j ∈ range e, y j) / T - e) := by simp [prod_mul_distrib, ← exp_sum, sum_div]
    _ ≤ T ^ e := mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (sub_nonpos.2 ((div_le_iff₀ pos).2 mean)))

/-- Theorem 1.1 for depth at most `d`. All that is needed of exact depth is that there are at least `d` gates. -/
theorem size_lower_bound (h : InSizeDepth .threshold (parity n) s d) (hn : 3 ≤ n) (hd : 2 ≤ d) (hs : d ≤ s) :
    (d - 1 : ℝ) / 10 ^ 5 * (n / ⌈logb 2 n⌉₊ ^ 2 : ℝ) ^ (1 / (d - 1) : ℝ) < s := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, Λ, hC, size, computes⟩ := exists_layers h
  have e_pos : (0 : ℝ) < e := Nat.cast_pos.2 (by omega)
  have e_le : (e : ℝ) ≤ s := Nat.cast_le.2 (by omega)
  have log_pos : (0 : ℝ) < ⌈logb 2 n⌉₊ :=
    Nat.cast_pos.2 (Nat.ceil_pos.2 (logb_pos one_lt_two (Nat.one_lt_cast.2 (by omega))))
  have gates : ∑ j ∈ range e, (Λ.width j : ℝ) ≤ s := by exact_mod_cast Λ.sum_width_le.trans size
  have power : (n / ⌈logb 2 n⌉₊ ^ 2 : ℝ) < (10 ^ 5 * s / e : ℝ) ^ e := calc
    _ < ∏ j ∈ range e, max 1 (10 ^ 5 * Λ.width j : ℝ) :=
        (div_lt_iff₀ (pow_pos log_pos 2)).2 (by exact_mod_cast Λ.product_of_widths hC computes hn)
    _ ≤ (10 ^ 5 * s / e : ℝ) ^ e :=
        prod_max_one_le (fun j => by positivity) ((le_div_iff₀ e_pos).2 (by linarith))
          (by rw [← mul_sum, mul_div_cancel₀ _ e_pos.ne']; linarith)
  have root := rpow_lt_rpow (by positivity) power (inv_pos.2 e_pos)
  rw [pow_rpow_inv_natCast (by positivity) (by omega), lt_div_iff₀ e_pos] at root
  rw [Nat.cast_succ, add_sub_cancel_right, one_div]
  linarith

/-- **Theorem 1.1.** -/
theorem parity_lower_bound : ParityLowerBound := fun _ _ hn hd C hC ⟨path, longest⟩ computes =>
  size_lower_bound ((inSizeDepth_of_paths hC longest).congr fun x => (computes x).symm) hn hd (path.le C.depthAtMost_size)

/-- Parity needs depth two. -/
theorem two_le_depth (h : InSizeDepth .threshold (parity n) s d) (hn : 2 ≤ n) : 2 ≤ d := by
  by_contra! shallow
  obtain ⟨C, Λ, hC, -, computes⟩ := exists_layers (e := 0) (h.mono le_rfl (by omega))
  have nothing : Λ.ConstantBelow 0 (fun _ => false) univ := fun g hg => absurd hg (Nat.not_lt_zero _)
  exact absurd (nothing.card_lt_two hC computes) (by rw [card_univ, Fintype.card_fin]; omega)

/-- **Counting is optimal up to logarithms.** -/
theorem counting_is_optimal : CountingIsOptimal := by
  intro d hd
  have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have layers : (0 : ℝ) < d - 1 := sub_pos.2 (Nat.one_lt_cast.2 hd)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (d - 1) := ⟨_, rfl⟩
  refine ⟨(d - 1) / 10 ^ 5 / 4 ^ α / d, 2 * d + 3 ^ (d - 1), by positivity, fun n hn => ⟨?_, fun s h => ?_⟩⟩
  · -- From above, the counting circuit searches all the counts.
    obtain ⟨f, s, W, circuit, size, weights, correct⟩ := counting_in_range n 0 (R := n) hd (Nat.one_le_cast.2 (by omega))
    refine ⟨s, W, circuit.congr fun x => (correct x (Nat.zero_le _) (by simpa using card_finset_fin_le {i | x i})).symm,
      size.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)), weights.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * d) n.cast_nonneg]
  · -- From below, apply Theorem 1.1 with `s d` for the number of gates, and use `⌈log n⌉ ≤ 2 log n`.
    have gates : 2 ≤ s := two_le_depth h.size.depth (by omega)
    have bound := size_lower_bound (h.mono (Nat.le_mul_of_pos_right s (by omega : 0 < d)) le_rfl) hn hd
      (Nat.le_mul_of_pos_left d (by omega))
    have log : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
    rw [← mul_one_div 2, ← hα]
    rw [← hα, Nat.cast_mul] at bound
    generalize logb 2 n = L at *
    have L_pos : 0 < L := by linarith
    have ceiling : (⌈L⌉₊ : ℝ) ^ 2 ≤ 4 * L ^ 2 := by
      linarith [pow_le_pow_left₀ ⌈L⌉₊.cast_nonneg (by linarith [Nat.ceil_lt_add_one L_pos.le] : ⌈L⌉₊ ≤ 2 * L) 2]
    have rounding := calc
      (n : ℝ) ^ α / (4 ^ α * L ^ (2 * α)) = (n / (4 * L ^ 2)) ^ α := by
          rw [div_rpow n.cast_nonneg (by positivity), mul_rpow (by norm_num) (sq_nonneg L), rpow_mul L_pos.le, rpow_two]
      _ ≤ (n / ⌈L⌉₊ ^ 2 : ℝ) ^ α := by rw [hα]; gcongr
    calc _ = (d - 1) / 10 ^ 5 * ((n : ℝ) ^ α / (4 ^ α * L ^ (2 * α))) / d := by ring
      _ ≤ s := (div_le_iff₀ d_pos).2 ((mul_le_mul_of_nonneg_left rounding (by positivity)).trans bound.le)

end ParityThreshold
