import Standards.Fips186
import Theorems.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Appendix C.1, which computes with real numbers, and Table B.1 against it. -/
namespace Standards.Fips186
open Real Finset

/-- C.1, formula (2): `p_(k,t)`, which also depends on `M`. -/
noncomputable def errorBound (k t M : ℕ) : ℝ :=
  2.00743 * log 2 * k * 2 ^ (-k : ℤ) * (2 ^ (k - 2 - M * t : ℤ) + 8 * (π ^ 2 - 6) / 3 * 2 ^ (k - 2 : ℤ) *
    ∑ m ∈ Icc 3 M, 2 ^ (m - (m - 1) * t : ℤ) * ∑ j ∈ Icc 2 m, 1 / 2 ^ (j + (k - 1) / j : ℝ))

/-- C.1, algorithm (1): the values of `t` that step 1.1.2 admits. The algorithm stops at the least. -/
def admitted (k : ℕ) (ptarget : ℝ) : Set ℕ :=
  {t | t ∈ Icc 1 ⌈-logb 2 ptarget / 2⌉₊ ∧ ∃ M ∈ Icc 3 ⌊2 * √(k - 1) - 1⌋₊, errorBound k t M ≤ ptarget}

/-! ## Rational bounds -/

private def sums {F : Type} [Field F] (w : ℕ → F) (t M : ℕ) : F :=
  ∑ m ∈ Icc 3 M, 2 ^ (m - (m - 1) * t : ℤ) * ∑ j ∈ Icc 2 m, w j

private noncomputable def weight (k j : ℕ) : ℝ := 1 / 2 ^ (j + (k - 1) / j : ℝ)

private theorem errorBound_eq (k t M : ℕ) : errorBound k t M =
    2.00743 * log 2 * (k / 4) * (1 / 2 ^ (M * t) + 8 * (π ^ 2 - 6) / 3 * sums (weight k) t M) := by
  simp only [errorBound, sums, weight, zpow_sub₀ (two_ne_zero' ℝ), zpow_neg, ← Nat.cast_mul, zpow_natCast]
  field_simp; ring

private theorem constants : (1.3914 ≤ 2.00743 * log 2 ∧ 2.00743 * log 2 ≤ 1.3915) ∧
    10.31 ≤ 8 * (π ^ 2 - 6) / 3 ∧ 8 * (π ^ 2 - 6) / 3 ≤ 10.32 := by
  have := log_two_gt_d9; have := log_two_lt_d9; have := pi_gt_d4; have := pi_lt_d4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

private theorem weight_pos (k j : ℕ) : 0 < weight k j := by unfold weight; positivity

private theorem sums_mono {v w : ℕ → ℝ} {t t' M M' : ℕ} (h0 : ∀ j, 0 ≤ w j) (h : ∀ j ∈ Icc 2 M, v j ≤ w j)
    (ht : t' ≤ t) (hM : M ≤ M') : sums v t M ≤ sums w t' M' := by
  refine le_trans (sum_le_sum fun m hm => ?_) (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hM)
    fun _ _ _ => mul_nonneg (by positivity) (sum_nonneg fun j _ => h0 j))
  have : (3 : ℤ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => h j (Icc_subset_Icc_right (mem_Icc.1 hm).2 hj))
    (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by nlinarith [Int.ofNat_le.2 ht]))
    (sum_nonneg fun j _ => h0 j)

private theorem sums_nonneg {w : ℕ → ℝ} (h0 : ∀ j, 0 ≤ w j) (t M : ℕ) : 0 ≤ sums w t M :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun j _ => h0 j)

private theorem cast_sums (w : ℕ → ℚ) (t M : ℕ) : (sums w t M : ℚ) = sums (fun j => (w j : ℝ)) t M := by
  simp [sums]

/-- Four terms of the series of `2^x`. -/
private def two (x : ℚ) : ℚ := ∑ i ∈ range 4, (0.6931 * x) ^ i / i.factorial

private theorem two_le {x : ℚ} (h : 0 ≤ x) : 0 < two x ∧ two x ≤ (2 : ℝ) ^ (x : ℝ) := by
  refine ⟨sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩, ?_⟩
  have : (0 : ℝ) ≤ x := by exact_mod_cast h
  have := log_two_gt_d9
  rw [rpow_def_of_pos two_pos]
  refine le_trans ?_ (exp_le_exp.2 (show (0.6931 * x : ℝ) ≤ log 2 * x by nlinarith))
  simpa [two] using sum_le_exp_of_nonneg (x := 0.6931 * x) (by positivity) 4

private def above (k j : ℕ) : ℚ := 1 / (2 ^ (j + (k - 1) / j) * two (((k - 1) % j : ℕ) / j))
private def below (k j : ℕ) : ℚ := two (1 - ((k - 1) % j : ℕ) / j) / 2 ^ (j + (k - 1) / j + 1)

private theorem weight_bounds {k j : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j) :
    below k j ≤ weight k j ∧ weight k j ≤ above k j := by
  have hj' : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hr : (((k - 1) % j : ℕ) / j : ℚ) ≤ 1 := (div_le_one hj').2 (by exact_mod_cast (Nat.mod_lt _ (by omega)).le)
  have e : (j + (k - 1) / j : ℝ) = (j + (k - 1) / j : ℕ) + ((((k - 1) % j : ℕ) / j : ℚ) : ℝ) := by
    have : (j * ((k - 1) / j : ℕ) + ((k - 1) % j : ℕ) : ℝ) = k - 1 := by
      rw [← Nat.cast_pred hk]; exact_mod_cast Nat.div_add_mod ..
    have : (j : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; linarith
  have h1 := two_le (show 0 ≤ (((k - 1) % j : ℕ) / j : ℚ) by positivity)
  have h2 := (two_le (sub_nonneg.2 hr)).2
  rw [weight, e, rpow_add two_pos, rpow_natCast, above, below]
  generalize (((k - 1) % j : ℕ) / j : ℚ) = x at *
  have : (0 : ℝ) < two x := by exact_mod_cast h1.1
  rw [Rat.cast_sub, rpow_sub two_pos, Rat.cast_one, rpow_one] at h2
  push_cast
  refine ⟨(div_le_div_of_nonneg_right h2 (by positivity)).trans_eq (by field_simp; ring), ?_⟩
  gcongr; exact h1.2

private theorem weight_anti {k k' j : ℕ} (hj : 2 ≤ j) (hk : 2 * j ≤ k) (h : k ≤ k') :
    k' * weight k' j ≤ k * weight k j := by
  have hj : (0 : ℝ) < j := by positivity
  have hk : (2 * j : ℝ) ≤ k := by exact_mod_cast hk
  have h : (0 : ℝ) ≤ (k' - k) / j := div_nonneg (by simpa using h) hj.le
  have h2 := add_one_le_exp (log 2 * ((k' - k) / j))
  rw [← rpow_def_of_pos two_pos] at h2
  rw [weight, weight, show (j + (k' - 1) / j : ℝ) = j + (k - 1) / j + (k' - k) / j by ring, rpow_add two_pos _ (_ / _),
    mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_left_comm, mul_comm (k' : ℝ)]
  gcongr
  have e : (k' : ℝ) = k + j * ((k' - k) / j) := by field_simp; ring
  generalize ((k' - k) / j : ℝ) = x at *
  have := mul_le_mul_of_nonneg_right log_two_gt_d9.le h
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ k by positivity)]

/-- A bound for all lengths from `k` to `K`. -/
private def upper (k K t M : ℕ) : ℚ := 1.3915 * (K / 4 * (1 / 2 ^ (M * t)) + 10.32 * (k / 4 * sums (above k) t M))
private def lower (k t M M' : ℕ) : ℚ := 1.3914 * (k / 4) * (1 / 2 ^ (M * t) + 10.31 * sums (below k) t M')

private theorem le_upper {k k' K t M : ℕ} (hk : k' ∈ Icc k K) (hM : 2 * M ≤ k) :
    errorBound k' t M ≤ upper k K t M := by
  have := constants
  have := sums_nonneg (fun j => (weight_pos k' j).le) t M
  have e (a : ℝ) (w) : a / 4 * sums w t M = sums (fun j => a * w j) t M / 4 := by
    simp only [sums, mul_sum, sum_div]; congr! 2; ring
  have : k' / 4 * sums (weight k') t M ≤ k / 4 * sums (fun j => (above k j : ℝ)) t M := by
    rw [e, e]; gcongr
    refine sums_mono (fun j => ?_) (fun j hj => ?_) le_rfl le_rfl
    · have := (two_le (show 0 ≤ (((k - 1) % j : ℕ) / j : ℚ) by positivity)).1; unfold above; positivity
    · rw [mem_Icc] at hj hk
      exact (weight_anti hj.1 (by omega) hk.1).trans (by gcongr; exact (weight_bounds (by omega) hj.1).2)
  have : 0 ≤ 8 * (π ^ 2 - 6) / 3 := by linarith
  rw [errorBound_eq, upper, mul_assoc, mul_add, mul_left_comm _ _ (sums ..)]; push_cast [cast_sums]
  gcongr
  · linarith
  · exact (mem_Icc.1 hk).2
  · linarith

private theorem lower_le {k t t' M M₁ M₂ : ℕ} (hk : 1 ≤ k) (ht : t' ≤ t) (h₁ : M ≤ M₁) (h₂ : M₂ ≤ M) :
    lower k t M₁ M₂ ≤ errorBound k t' M := by
  have := constants
  have := sums_nonneg (fun j => (weight_pos k j).le) t' M
  have : sums (fun j => (below k j : ℝ)) t M₂ ≤ sums (weight k) t' M :=
    sums_mono (fun j => (weight_pos k j).le) (fun j hj => (weight_bounds hk (mem_Icc.1 hj).1).1) ht h₂
  have : (1 / 2 ^ (M₁ * t) : ℝ) ≤ 1 / 2 ^ (M * t') := by gcongr; norm_num
  rw [errorBound_eq, lower]; push_cast [cast_sums]
  refine (mul_le_mul_of_nonneg_left (add_le_add this (?_ : _ ≤ 8 * (π ^ 2 - 6) / 3 * sums (weight k) t' M))
    (by positivity)).trans ?_
  · nlinarith
  · have : 0 ≤ 8 * (π ^ 2 - 6) / 3 := by linarith
    gcongr; linarith

private theorem cast_le {x : ℚ} {b s : ℕ} : x ≤ 1 / b ^ s ↔ (x : ℝ) ≤ 1 / b ^ s := by
  rw [← Rat.cast_le (K := ℝ)]; simp

private theorem le_top {k M : ℕ} (h : (M + 1) ^ 2 + 4 ≤ 4 * k) : M ≤ ⌊2 * √(k - 1) - 1⌋₊ := by
  refine Nat.le_floor (le_sub_iff_add_le.2 ((div_le_iff₀' two_pos).1 (le_sqrt_of_sq_le ?_)))
  have : ((M + 1) ^ 2 + 4 : ℝ) ≤ 4 * k := by exact_mod_cast h
  linarith [div_pow (M + 1 : ℝ) 2 2]

/-- `t` rounds meet the target `2^-s` for all lengths from `k` to `K`. -/
private abbrev Enough (k K s t : ℕ) : Prop := let M := (s + 14) / t + 1
  1 ≤ t ∧ 2 * t ≤ s ∧ 3 ≤ M ∧ (M + 1) ^ 2 + 4 ≤ 4 * k ∧ 2 * M ≤ k ∧ upper k K t M ≤ 1 / (2 : ℕ) ^ s

private theorem Enough.mem {k k' K s t : ℕ} (h : Enough k K s t) (hk : k' ∈ Icc k K) :
    t ∈ admitted k' (1 / 2 ^ s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨mem_Icc.2 ⟨h1, ?_⟩, _, mem_Icc.2 ⟨h3, le_top (h4.trans (by have := mem_Icc.1 hk; omega))⟩,
    (le_upper hk h5).trans (cast_le.1 h6)⟩
  rw [one_div, logb_inv, logb_pow, logb_self_eq_one one_lt_two, ← Nat.cast_le (α := ℝ)]
  have : (2 * t : ℝ) ≤ s := by exact_mod_cast h2
  exact le_trans (by linarith) (Nat.le_ceil _)

/-- `t - 1` rounds miss the target: the first term is too large for a small `M`, and the sums are for a large one. -/
private abbrev Needed (k s t : ℕ) : Prop := let M := (s + 5) / (t - 1)
  1 ≤ k ∧ 1 / (2 : ℕ) ^ s < lower k (t - 1) M 0 ∧ 1 / (2 : ℕ) ^ s < lower k (t - 1) k (M + 1)

private theorem Needed.bound {k s t : ℕ} (h : Needed k s t) : t ∈ lowerBounds (admitted k (1 / 2 ^ s)) := by
  rintro t' ⟨-, M, hM, h'⟩
  by_contra ht
  have hk : M ≤ k := (mem_Icc.1 hM).2.trans (Nat.floor_le_of_le (by
    have := sq_sqrt (show (0 : ℝ) ≤ k - 1 by simpa using h.1); nlinarith [sq_nonneg (√(k - 1) - 1)]))
  rcases le_or_gt M ((s + 5) / (t - 1)) with hM | hM
  · exact h.2.1.not_ge (cast_le.2 ((lower_le h.1 (by omega) hM M.zero_le).trans h'))
  · exact h.2.2.not_ge (cast_le.2 ((lower_le h.1 (by omega) hk hM).trans h'))

/-! ## Table B.1 -/

private theorem cells : ∀ row ∈ TableB1, ∀ cell ∈ [row.2.1, row.2.2],
    (Enough (row.1.1 + 1) 2030 cell.1 cell.2.1 ∧ Needed (row.1.1 + 1) cell.1 cell.2.1 ∧ row.1.1 + 1 ≤ 2030) ∧
    Enough row.1.2 row.1.2 cell.1 cell.2.2 ∧ Needed row.1.2 cell.1 cell.2.2 := by decide +kernel

/-- Table B.1: each entry is what algorithm (1) of C.1 gives, for the least length of an auxiliary prime and for
the length of `p` and `q`. -/
theorem TableB1_eq : ∀ row ∈ TableB1, ∀ cell ∈ [row.2.1, row.2.2],
    IsLeast (admitted (row.1.1 + 1) (1 / 2 ^ cell.1)) cell.2.1 ∧ IsLeast (admitted row.1.2 (1 / 2 ^ cell.1)) cell.2.2 :=
  fun r hr c hc => have ⟨⟨a, b, h⟩, c, d⟩ := cells r hr c hc
    ⟨⟨a.mem (left_mem_Icc.2 h), b.bound⟩, c.mem (by simp), d.bound⟩

/-- Table B.1: the rounds for auxiliary primes meet the target for the greater lengths too, up to the greatest sum
in Table A.1. -/
theorem TableB1_auxiliary : ∀ row ∈ TableB1, ∀ cell ∈ [row.2.1, row.2.2], ∀ k ∈ Icc (row.1.1 + 1) 2030,
    cell.2.1 ∈ admitted k (1 / 2 ^ cell.1) :=
  fun r hr c hc _ => (cells r hr c hc).1.1.mem

/-! ## The bound `4^-t` -/

private theorem errorBound_le (k M : ℕ) {t : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    errorBound k t M ≤ errorBound k 1 M * 4 / 4 ^ t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have := constants
  have h1 : (1 / 2 ^ (M * (t + 1)) : ℝ) ≤ 1 / 2 ^ (M * 1) / 4 ^ t := by
    rw [div_div, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    gcongr; norm_num; nlinarith
  have h2 : sums (weight k) (t + 1) M ≤ sums (weight k) 1 M / 4 ^ t := by
    rw [sums, sums, sum_div]
    refine sum_le_sum fun m hm => ?_
    have : (3 : ℤ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
    rw [mul_div_right_comm, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by push_cast; nlinarith))
      (sum_nonneg fun j _ => (weight_pos k j).le)
  have : 0 ≤ 8 * (π ^ 2 - 6) / 3 := by linarith
  have : 0 ≤ 2.00743 * log 2 := by linarith
  rw [errorBound_eq, errorBound_eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ‹_›)) (by positivity)).trans_eq ?_
  field_simp; ring

private theorem large {k : ℕ} (hk : 122 ≤ k) : errorBound k 1 ⌊2 * √(k - 1) - 1⌋₊ ≤ 1 / 4 := by
  have hk : (122 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : 11 ≤ √(k - 1 : ℝ) := le_sqrt_of_sq_le (by linarith)
  have e : (k : ℝ) = √(k - 1) ^ 2 + 1 := by rw [sq_sqrt (by linarith)]; ring
  have h1 := Nat.floor_le (show 0 ≤ 2 * √(k - 1 : ℝ) - 1 by linarith)
  have h2 := Nat.lt_floor_add_one (2 * √(k - 1 : ℝ) - 1)
  have hw (j : ℕ) (hj : 2 ≤ j) : weight k j ≤ 1 / 2 ^ (2 * √(k - 1 : ℝ)) := by
    have : (0 : ℝ) < j := by positivity
    unfold weight; gcongr; norm_num
    rw [← sub_le_iff_le_add', le_div_iff₀ this]; nlinarith [sq_nonneg (√(k - 1 : ℝ) - j)]
  generalize ⌊2 * √(k - 1 : ℝ) - 1⌋₊ = M at *
  generalize √(k - 1 : ℝ) = u at *
  have hp : 286 * u ^ 4 ≤ 2 ^ (2 * u) := by
    have := log_two_gt_d9
    have h := add_one_le_exp (log 2 * ((u - 11) / 2))
    rw [← rpow_def_of_pos two_pos] at h
    calc _ ≤ 2 ^ 22 * (u / 11) ^ 4 := by nlinarith [pow_pos (show 0 < u by linarith) 4]
      _ ≤ 2 ^ 22 * ((2 : ℝ) ^ ((u - 11) / 2)) ^ 4 := by gcongr; nlinarith
      _ = _ := by
        rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two, ← rpow_add two_pos]; congr 1; push_cast; ring
  have hs : sums (weight k) 1 M ≤ M * (2 * (M * (1 / 2 ^ (2 * u)))) := by
    refine (sums_mono (fun _ => by positivity) (fun j hj => hw j (mem_Icc.1 hj).1) le_rfl le_rfl).trans
      ((sum_le_card_nsmul _ _ _ fun m hm => ?_).trans (b := _ • (2 * (M * (1 / 2 ^ (2 * u))) : ℝ)) ?_)
    · have : ((m + 1 - 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (show _ ≤ M by have := mem_Icc.1 hm; omega)
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_one, mul_one, sub_sub_cancel, zpow_one]
      gcongr
    · have : ((M + 1 - 3 : ℕ) : ℝ) ≤ M := by exact_mod_cast (show _ ≤ M by omega)
      rw [Nat.card_Icc, nsmul_eq_mul]; gcongr
  have hf : (1 / 2 ^ (M * 1) : ℝ) ≤ 4 * (1 / 2 ^ (2 * u)) := by
    rw [mul_one, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← rpow_natCast,
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_add two_pos]
    gcongr <;> linarith
  have := constants
  have := sums_nonneg (fun j => (weight_pos k j).le) 1 M
  have : 0 ≤ 8 * (π ^ 2 - 6) / 3 := by linarith
  have hM : (M : ℝ) ≤ 2 * u := by linarith
  calc _ ≤ 1.3915 * (k / 4) * (4 * (1 / 2 ^ (2 * u)) + 10.32 * (2 * u * (2 * (2 * u * (1 / 2 ^ (2 * u)))))) := by
        rw [errorBound_eq]; gcongr
        · linarith
        · linarith
        · exact hs.trans (by gcongr)
    _ = 1.3915 * (k / 4) * (4 + 10.32 * (8 * u ^ 2)) / 2 ^ (2 * u) := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), e]
      have : 121 ≤ u ^ 2 := by nlinarith
      nlinarith

/-- C.1, the warning: from `k = 51` on, formula (2) gives at most `4^-t` for some `M` of step 1.1. -/
theorem errorBound_le_four_pow {k t : ℕ} (hk : 51 ≤ k) (ht : 1 ≤ t) :
    ∃ M ∈ Icc 3 ⌊2 * √(k - 1) - 1⌋₊, errorBound k t M ≤ 1 / 4 ^ t := by
  obtain ⟨M, hM, h⟩ : ∃ M ∈ Icc 3 ⌊2 * √(k - 1) - 1⌋₊, errorBound k 1 M ≤ 1 / 4 := by
    rcases le_or_gt 122 k with h | h
    · exact ⟨_, mem_Icc.2 ⟨le_top (by omega), le_rfl⟩, large h⟩
    · have : ∀ k ∈ Ico 51 122, ∃ M ∈ [7, 10], 3 ≤ M ∧ upper k k 1 M ≤ 1 / (4 : ℕ) ^ 1 ∧ M ≤ 10 := by decide +kernel
      obtain ⟨M, -, h3, hM, h10⟩ := this k (mem_Ico.2 ⟨hk, h⟩)
      exact ⟨M, mem_Icc.2 ⟨h3, h10.trans (le_top (by omega))⟩,
        (le_upper (left_mem_Icc.2 le_rfl) (by omega)).trans (by simpa using cast_le.1 hM)⟩
  exact ⟨M, hM, (errorBound_le k M ht (by have := mem_Icc.1 hM; omega)).trans (by gcongr; linarith)⟩

/-- C.1: from `k = 51` on, algorithm (1) accepts some `t`, at the latest the last. -/
theorem ceil_mem_admitted {k : ℕ} {ptarget : ℝ} (hk : 51 ≤ k) (h : 0 < ptarget ∧ ptarget < 1) :
    ⌈-logb 2 ptarget / 2⌉₊ ∈ admitted k ptarget := by
  have h1 : 1 ≤ ⌈-logb 2 ptarget / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith [logb_neg one_lt_two h.1 h.2])
  obtain ⟨M, hM, h'⟩ := errorBound_le_four_pow hk h1
  refine ⟨mem_Icc.2 ⟨h1, le_rfl⟩, M, hM, h'.trans ?_⟩
  rw [← logb_le_logb one_lt_two (by positivity) h.1, one_div, logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
    logb_pow, logb_self_eq_one one_lt_two]
  push_cast; linarith [Nat.le_ceil (-logb 2 ptarget / 2)]

/-- C.1: for `k = 50` it can run out of values of `t`. -/
theorem admitted_fifty : admitted 50 (1 / 4) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun t ⟨ht, M, hM, h⟩ => ?_
  have : ∀ M ≤ 13, ¬lower 50 1 M M ≤ 1 / (4 : ℕ) ^ 1 := by decide +kernel
  refine this M ((mem_Icc.1 hM).2.trans (Nat.floor_le_of_le ?_)) (cast_le.2 ((lower_le (by omega)
    ((mem_Icc.1 ht).2.trans (Nat.ceil_le.2 ?_)) le_rfl le_rfl).trans (by simpa using h)))
  · have : √((50 : ℕ) - 1) ≤ 7 := sqrt_le_iff.2 (by norm_num)
    push_cast at this ⊢; linarith
  · rw [one_div, logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two]; norm_num

end Standards.Fips186
