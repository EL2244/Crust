import ConcreteGap.Halves.Criterion
import Shared.Probability.Concentration.SubGaussian

/-!
# Choosing one good outcome

We need one coloring for which the cut is small and many other quantities are not far above their means. It is enough to
add the excesses over the thresholds to the size of the cut, and to take an outcome for which the sum is at most its mean.
-/

namespace ConcreteGap
open Real

variable {Ω : Type} {μ : Law Ω} {X : Ω → ℝ} {Λ : ℚ} {q B : ℝ}

theorem exp_neg_quarters_le (b : ℕ) : exp (-1 - b / 4) ≤ 0.368 * 0.779 ^ b := by
  have quarter : exp (-(1 / 4)) ≤ 0.77881 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc exp (-1 - b / 4) = exp (-(1 / 4)) ^ 4 * exp (-(1 / 4)) ^ b := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
        exact congrArg _ (by push_cast; ring)
    _ ≤ 0.77881 ^ 4 * 0.779 ^ b := by gcongr; linarith
    _ ≤ _ := by gcongr; norm_num

/-- The tail bound, in the units of the criterion. It comes from `y₊ ≤ exp (z y - 1) / z`. -/
theorem Tail.ex_excess_le (t : Tail) (hα : 0 < t.α) (hΛ : 0 < Λ) (hq : 0 < q) (h : μ.SubGaussian X (Λ * q * B)) :
    μ.ex (fun x => max (X x - μ.ex X - (t.α * B + t.offset Λ * q)) 0) ≤ t.excess Λ * q := by
  have hα : (0 : ℝ) < t.α := by exact_mod_cast hα
  have hΛ : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  set threshold := t.α * B + t.offset Λ * q with hthreshold
  obtain ⟨z, pos, hz⟩ : ∃ z : ℝ, 0 < z ∧ z = 2 * t.α / (Λ * q) := ⟨_, by positivity, rfl⟩
  calc μ.ex (fun x => max (X x - μ.ex X - threshold) 0)
      ≤ μ.ex fun x => exp (z * (X x - μ.ex X)) * exp (-z * threshold - 1) / z :=
        μ.ex_mono fun x => max_le (by
          rw [le_div_iff₀ pos, ← exp_add]
          exact le_trans (by linarith) (add_one_le_exp _)) (by positivity)
    _ ≤ exp (Λ * q * B * z ^ 2 / 2) * exp (-z * threshold - 1) / z := by
        rw [μ.ex_div_const, μ.ex_mul_const]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h z) (exp_pos _).le) pos.le
    _ = exp (-1 - t.b / 4) / z := by
        rw [← exp_add]
        congr 2
        rw [hthreshold, hz, offset]
        push_cast
        field_simp
        ring
    _ ≤ 0.368 * 0.779 ^ t.b / z := div_le_div_of_nonneg_right (exp_neg_quarters_le _) pos.le
    _ = _ := by
        rw [hz, excess]
        push_cast
        field_simp

/-- The same bound below the mean. -/
theorem Tail.ex_shortfall_le (t : Tail) (hα : 0 < t.α) (hΛ : 0 < Λ) (hq : 0 < q) (h : μ.SubGaussian X (Λ * q * B)) :
    μ.ex (fun x => max (μ.ex X - X x - (t.α * B + t.offset Λ * q)) 0) ≤ t.excess Λ * q := by
  have := t.ex_excess_le (μ := μ) (X := fun x => -X x) (B := B) hα hΛ hq fun z => by
    have := h (-z)
    rw [neg_sq] at this
    exact le_trans (μ.ex_congr fun x => by rw [μ.ex_neg]; exact congrArg _ (by ring)).le this
  simpa only [μ.ex_neg, neg_sub_neg] using this

/-- The same bound on both sides. -/
theorem Tail.ex_abs_le (t : Tail) (hα : 0 < t.α) (hΛ : 0 < Λ) (hq : 0 < q) (h : μ.SubGaussian X (Λ * q * B))
    (centered : μ.ex X = 0) : μ.ex (fun x => |X x|) ≤ t.α * B + t.offset Λ * q + 2 * (t.excess Λ * q) := by
  have above := t.ex_excess_le hα hΛ hq h
  have below := t.ex_shortfall_le hα hΛ hq h
  generalize t.α * B + t.offset Λ * q = threshold at *
  simp only [centered, zero_sub, sub_zero] at above below
  have := μ.ex_mono (φ := fun x => |X x|)
    (ψ := fun x => threshold + max (X x - threshold) 0 + max (-X x - threshold) 0) fun x => by grind
  rw [μ.ex_add, μ.ex_add, μ.ex_const] at this
  linarith

/-- If the law has a symmetry that keeps `C` and negates `O`, we may ask for `0 ≤ O`, at twice the penalty `Z`. -/
theorem exists_good_outcome {flip : Ω → Ω} (symmetric : μ.map flip = μ) {C O Z : Ω → ℝ} (even : ∀ x, C (flip x) = C x)
    (odd : ∀ x, O (flip x) = -O x) (nonneg : ∀ x, 0 ≤ Z x) :
    ∃ x ∈ μ.support, 0 ≤ O x ∧ C x + Z x ≤ μ.ex C + 2 * μ.ex Z := by
  obtain ⟨x, mem, small⟩ := μ.exists_mem_le_ex fun x => C x + Z x + Z (flip x)
  rw [μ.ex_add, μ.ex_add, ← μ.ex_map flip Z, symmetric] at small
  rcases le_total 0 (O x) with h | h
  · exact ⟨x, mem, h, by linarith [nonneg (flip x)]⟩
  · refine ⟨flip x, ?_, by linarith [odd x], by linarith [even x, nonneg x]⟩
    rw [← symmetric]
    exact Law.mem_support_map.2 ⟨x, mem, rfl⟩

/-- One bound for many variables. Those of the same level are within `r` of each other, and every 40 levels the tail gets
smaller by a constant factor. -/
theorem exists_bound_of_levels {ι : Type} {X : ι → Ω → ℝ} {t r e : ℝ} (level : ι → ℕ) (n : ℕ) (he : 0 ≤ e)
    (bounded : ∀ i, level i < 40 * n) (close : ∀ i j, level i = level j → ∀ x, X i x ≤ X j x + r)
    (tails : ∀ i, μ.ex (fun x => max (X i x - t) 0) ≤ e * 0.779 ^ (level i / 40)) :
    ∃ Z : Ω → ℝ, (∀ x, 0 ≤ Z x) ∧ μ.ex Z ≤ 181 * e ∧ ∀ i x, X i x ≤ t + r + Z x := by
  have one (k : ℕ) : ∃ Z : Ω → ℝ, (∀ x, 0 ≤ Z x) ∧ μ.ex Z ≤ e * 0.779 ^ (k / 40) ∧
      ∀ i, level i = k → ∀ x, X i x ≤ t + r + Z x := by
    by_cases used : ∃ j, level j = k
    · obtain ⟨j, rfl⟩ := used
      exact ⟨_, fun _ => le_max_right _ _, tails j, fun i same x => by linarith [close i j same x, le_max_left (X j x - t) 0]⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, by rw [μ.ex_const]; positivity, fun i same => (used ⟨i, same⟩).elim⟩
  choose Z nonneg mean bound using one
  have geometric (n : ℕ) : ∑ k ∈ Finset.range (40 * n), (0.779 : ℝ) ^ (k / 40) ≤ 181 * (1 - 0.779 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_congr (s₁ := Finset.range 40) (g := fun _ => 0.779 ^ n) rfl
        fun k hk => congrArg _ (by grind), Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 0.779 ^ n)]
  refine ⟨fun x => ∑ k ∈ Finset.range (40 * n), Z k x, fun x => Finset.sum_nonneg fun k _ => nonneg k x, ?_, fun i x => ?_⟩
  · rw [μ.ex_sum]
    refine (Finset.sum_le_sum fun k _ => mean k).trans ?_
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (geometric n) he, (by positivity : 0 ≤ e * 0.779 ^ n)]
  · linarith [bound _ i rfl x, Finset.single_le_sum (fun k _ => nonneg k x) (Finset.mem_range.2 (bounded i))]

end ConcreteGap
