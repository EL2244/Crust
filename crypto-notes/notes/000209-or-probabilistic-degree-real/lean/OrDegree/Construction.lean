import OrDegree.Background.ProbabilisticDegree

/-!
# The construction that treats each scale separately (Section 1)

`1 - OR` is computed as a product of factors `1 - ∑ xᵢ`, each summed over a random sample of the coordinates. A factor
vanishes if its sample picks up exactly one `1`. The smallest weights can instead be covered without error.
-/

noncomputable section

namespace OrDegree

open Finset Real

variable {ι : Type} [Fintype ι] {x : ι → Bool}

/-! ## Isolating a one -/

/-- The sample `A` picks up exactly one `1` of `x`. -/
def Isolates (A x : ι → Bool) : Prop := ∃ i, ∀ j, (A j && x j) = true ↔ j = i

/-- A sample at rate `q` isolates one of `w` ones with probability at least `w q (1 - w q)`. -/
theorem le_pr_isolates {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : ι → Bool) :
    #{i | x i} * q * (1 - #{i | x i} * q) ≤ ((coin q).iid ι).pr (Isolates · x) := by
  classical
  set X : Finset ι := {i | x i}
  let only (i : ι) (A : ι → Bool) := ∀ j ∈ X, A j = decide (j = i)
  have each (i) (hi : i ∈ X) : q * (1 - #X * q) ≤ ((coin q).iid ι).pr (only i) :=
    calc q * (1 - #X * q) ≤ q * (1 - q) ^ #X := by
          gcongr
          linarith [one_add_mul_sub_le_pow (a := 1 - q) (by linarith) #X]
      _ ≤ q * (1 - q) ^ #(X.erase i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) card_erase_le) h0
      _ = ∏ j ∈ X, (coin q).mass (j = i) := by
          rw [← mul_prod_erase X _ hi, ← prod_const]
          exact congrArg₂ _ (by simp [mass_coin h0 h1])
            (prod_congr rfl fun j hj => by simp [mass_coin h0 h1, ne_of_mem_erase hj])
      _ = _ := (Law.pr_pi_forall_mem _ X fun j b => b = decide (j = i)).symm
  calc _ ≤ ∑ i ∈ X, ((coin q).iid ι).pr (only i) := by simpa [mul_assoc] using sum_le_sum each
    _ = ((coin q).iid ι).ex fun A => #{i ∈ X | only i A} := (Law.ex_card_filter _ _ _).symm
    _ ≤ _ := Law.ex_mono _ fun A => ?_
  split_ifs with h
  · exact_mod_cast card_le_one.2 (by simp only [mem_filter, only]; grind)
  · rw [filter_eq_empty_iff.2 fun i hi alone => h ⟨i, by simp only [only, X, mem_filter, mem_univ] at hi alone; grind⟩]
    simp

variable (ι) in
/-- Independent samples for `s` scales, from weight `k` upward, with `4 t` samples at each. The scale of the weights
from `w` to `2 w` is sampled at rate `1 / (4 w)`. -/
def samples (k s t : ℕ) : Law (Fin s × Fin (4 * t) → ι → Bool) :=
  Law.pi fun a => (coin (1 / (4 * (k * 2 ^ a.1.val : ℕ)))).iid ι

/-- If the weight of `x` is at one of the scales, then very likely some sample isolates a one. -/
theorem pr_none_isolates_le {k s : ℕ} (hk : 0 < k) (heavy : k ≤ #{i | x i}) (covers : Fintype.card ι < k * 2 ^ s) (t : ℕ) :
    ((samples ι k s t).pr fun A => ∀ a, ¬Isolates (A a) x) ≤ 1 / 2 ^ t := by
  obtain ⟨a, below, above⟩ : ∃ a : Fin s, k * 2 ^ a.val ≤ #{i | x i} ∧ #{i | x i} ≤ 2 * (k * 2 ^ a.val) := by
    replace covers := (card_le_univ {i | x i}).trans_lt covers
    induction s with
    | zero => omega
    | succ s ih =>
      obtain lighter | here := lt_or_ge #{i | x i} (k * 2 ^ s)
      · exact (ih lighter).imp' Fin.castSucc fun _ => id
      · exact ⟨Fin.last s, here, by rw [pow_succ, ← mul_assoc] at covers; rw [Fin.val_last]; omega⟩
  let miss (w : ℕ) := ((coin (1 / (4 * w))).iid ι).pr fun A => ¬Isolates A x
  have right_scale {w : ℕ} (pos : 0 < w) (below : w ≤ #{i | x i}) (above : #{i | x i} ≤ 2 * w) : miss w ≤ 13 / 16 := by
    replace pos : (1 : ℝ) ≤ w := mod_cast pos
    have hit := le_pr_isolates (q := 1 / (4 * w)) (by positivity) ((div_le_one (by linarith)).2 (by linarith)) x
    replace below : (w : ℝ) ≤ #{i | x i} := mod_cast below
    replace above : (#{i | x i} : ℝ) ≤ 2 * w := mod_cast above
    rw [mul_one_div] at hit
    have low : 1 / 4 ≤ (#{i | x i} : ℝ) / (4 * w) := (le_div_iff₀ (by linarith)).2 (by linarith)
    have high : (#{i | x i} : ℝ) / (4 * w) ≤ 3 / 4 := (div_le_iff₀ (by linarith)).2 (by linarith)
    simp only [miss, Law.pr_not]
    linarith [mul_nonneg (sub_nonneg.2 low) (sub_nonneg.2 high)]
  have nonneg (w : ℕ) : 0 ≤ miss w ^ (4 * t) := pow_nonneg (Law.pr_nonneg _ _) _
  calc _ = ∏ a : Fin s, miss (k * 2 ^ a.val) ^ (4 * t) := by
        rw [samples, Law.pr_pi_forall _ fun _ A => ¬Isolates A x, Fintype.prod_prod_type]
        simp only [prod_const, card_univ, Fintype.card_fin, miss]
    _ ≤ miss (k * 2 ^ a.val) ^ (4 * t) := by
        rw [← mul_prod_erase _ _ (mem_univ a)]
        exact mul_le_of_le_one_right (nonneg _)
          (prod_le_one₀ (fun _ _ => nonneg _) fun _ _ => pow_le_one₀ (Law.pr_nonneg _ _) (Law.pr_le_one _ _))
    _ ≤ (13 / 16) ^ (4 * t) := pow_le_pow_left₀ (Law.pr_nonneg _ _) (right_scale (by positivity) below above) _
    _ ≤ 1 / 2 ^ t := by
        rw [pow_mul, ← one_div_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) t

/-! ## The polynomial -/

variable (F : Type*) [Field F]

/-- Cover the weights below `k` by the factors `1 - (x₁ + ⋯ + xₙ) / w`, and `s` scales above them by sampling. -/
theorem pdeg_OR_le_of_scales {k s : ℕ} (hk : 0 < k) (invertible : ∀ w ∈ Ico 1 k, (w : F) ≠ 0)
    (covers : Fintype.card ι < k * 2 ^ s) (t : ℕ) : pdeg F (1 / 2 ^ t) (OR ι) ≤ k - 1 + s * (4 * t) := by
  classical
  let factor (c : ι → F) (x : ι → Bool) := 1 - ∑ i, c i * bit (x i)
  have linear (c) : HasCubeDegreeLE (factor c) 1 := .sub (.const 1) (.sum fun i _ => (degree_bit i).const_mul _)
  refine pdeg_le (samples ι k s t)
    (fun A x => 1 - (∏ w ∈ Ico 1 k, factor (fun _ => (w : F)⁻¹) x) * ∏ a, factor (fun i => bit (A a i)) x)
    (fun A _ => .sub (.const 1) (.mono (.mul (.prod fun _ _ => linear _) (.prod fun _ _ => linear _)) (by simp)))
    fun x => ?_
  cases value : OR ι x
  · simp [OR_eq_false.1 value, factor, origin]
  obtain light | heavy := lt_or_ge #{i | x i} k
  · obtain ⟨i, hi⟩ := OR_eq_true.1 value
    have covered : #{i | x i} ∈ Ico 1 k := mem_Ico.2 ⟨card_pos.2 ⟨i, by simpa⟩, light⟩
    have zero : factor (fun _ => (#{i | x i} : F)⁻¹) x = 0 := by
      simp only [factor, ← mul_sum, bit, sum_boole, inv_mul_cancel₀ (invertible _ covered), sub_self]
    simp [prod_eq_zero (f := fun w : ℕ => factor (fun _ => (w : F)⁻¹) x) covered zero]
  · refine (Law.pr_mono _ fun A wrong a ⟨i, alone⟩ => wrong ?_).trans (pr_none_isolates_le hk heavy covers t)
    have zero : factor (fun i => bit (A a i)) x = 0 := by
      simp only [factor, ← bit_and]
      simp only [bit, alone, sum_ite_eq', mem_univ, ite_true, sub_self]
    rw [prod_eq_zero (mem_univ a) zero, mul_zero, sub_zero, bit_true]

/-- The construction of Beigel, Reingold and Spielman and of Tarui, over any field. -/
theorem pdeg_OR_le_classical {s : ℕ} (covers : Fintype.card ι < 2 ^ s) (t : ℕ) :
    pdeg F (1 / 2 ^ t) (OR ι) ≤ s * (4 * t) := by
  simpa using pdeg_OR_le_of_scales F one_pos (by simp) (by simpa using covers) t

theorem pdeg_OR_le_eight_mul {s : ℕ} (covers : Fintype.card ι < 2 ^ s) : pdeg F (1 / 3) (OR ι) ≤ s * 8 :=
  (pdeg_anti (by norm_num) (by norm_num)).trans (pdeg_OR_le_classical F covers 2)

theorem pdeg_OR_le_logb (hn : 2 ≤ Fintype.card ι) : pdeg F (1 / 3) (OR ι) ≤ 16 * logb 2 (Fintype.card ι) := by
  have bound : (pdeg F (1 / 3) (OR ι) : ℝ) ≤ (Nat.log 2 (Fintype.card ι) + 1) * 8 :=
    mod_cast pdeg_OR_le_eight_mul F (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card ι))
  have one : (1 : ℝ) ≤ Nat.log 2 (Fintype.card ι) := mod_cast Nat.log_pos one_lt_two hn
  have floor : Nat.log 2 (Fintype.card ι) ≤ logb 2 (Fintype.card ι) := natLog_le_logb _ 2
  linarith

/-- The construction of Bhandari, Harsha, Molli and Srinivasan, which merges the scales below `⌈ℓ⌉`. -/
theorem pdeg_OR_le [CharZero F] {ε : ℝ} (hn : 1 / 2 ^ Fintype.card ι ≤ ε) (half : ε ≤ 1 / 2) :
    pdeg F ε (OR ι) ≤ 10 * (logb 2 (1 / ε) * logb 2 (2 * Fintype.card ι / logb 2 (1 / ε))) := by
  have h0 : 0 < ε := hn.trans_lt' (by positivity)
  have error_iff (k : ℕ) : logb 2 (1 / ε) ≤ k ↔ 1 / 2 ^ k ≤ ε := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast, one_div_le h0 (by positivity)]
  have hℓ : 1 ≤ logb 2 (1 / ε) := by
    rwa [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one, le_one_div two_pos h0]
  generalize logb 2 (1 / ε) = ℓ at *
  set n := Fintype.card ι
  let k := ⌈ℓ⌉₊
  let s := Nat.log 2 (n / k) + 1
  have hk : 0 < k := Nat.ceil_pos.2 (by linarith)
  have k_le : k ≤ n := Nat.ceil_le.2 ((error_iff n).2 hn)
  have covers : n < k * 2 ^ s := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hk]
    exact Nat.lt_pow_succ_log_self one_lt_two _
  have few_scales : s ≤ logb 2 (2 * n / ℓ) := by
    have fits : (2 : ℝ) ^ Nat.log 2 (n / k) * k ≤ n :=
      mod_cast (Nat.le_div_iff_mul_le hk).1 (Nat.pow_log_le_self 2 (Nat.div_pos k_le hk).ne')
    have : (0 : ℝ) < n := mod_cast hk.trans_le k_le
    rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_natCast, le_div_iff₀ (by linarith), pow_succ]
    linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil ℓ) (pow_nonneg zero_le_two (Nat.log 2 (n / k)))]
  have bound : pdeg F ε (OR ι) ≤ 5 * k * s :=
    calc _ ≤ pdeg F (1 / 2 ^ k) (OR ι) := pdeg_anti (by positivity) ((error_iff k).1 (Nat.le_ceil ℓ))
      _ ≤ k - 1 + s * (4 * k) :=
        pdeg_OR_le_of_scales F hk (fun w hw => Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Ico.1 hw).1)) covers k
      _ ≤ 5 * k * s := by linarith [Nat.sub_le k 1, Nat.le_mul_of_pos_right k (show 0 < s from Nat.succ_pos _)]
  calc (pdeg F ε (OR ι) : ℝ) ≤ 5 * k * s := mod_cast bound
    _ ≤ 5 * (2 * ℓ) * logb 2 (2 * n / ℓ) := by
        gcongr
        linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ ℓ)]
    _ = _ := by ring

end OrDegree
