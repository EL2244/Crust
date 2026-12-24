import Standards.Sp80090b
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Choose.Sum

/-! The formulas of sections 2 and 3 and of Appendix D over the real numbers. -/
namespace Standards.Sp80090b
open Real Finset

noncomputable instance : Functions ℝ := ⟨(2 ^ ·), logb 2, log, sqrt, Int.ceil⟩

@[simp] theorem numeral_zero : @OfNat.ofNat ℝ 0 numeral = 0 := Nat.cast_zero
@[simp] theorem numeral_one : @OfNat.ofNat ℝ 1 numeral = 1 := Nat.cast_one

/-! ## 2.1 Min-entropy -/

section
variable {p : List ℝ} (h : p ≠ [] ∧ ∀ x ∈ p, ((0 : ℕ) : ℝ) < x)

/-- The second form of the definition. -/
theorem minEntropy_eq : minEntropy p h = -logb 2 (p.max h.1) := by
  have pos x (hx : x ∈ p) : 0 < x := by simpa using h.2 x hx
  refine (List.min_eq_iff _).2 ⟨List.mem_map_of_mem (List.max_mem _), ?_⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun x hx => neg_le_neg (logb_le_logb_of_le one_lt_two (pos x hx) (List.le_max_of_mem hx))

theorem exp2_minEntropy : 2 ^ (-minEntropy p h) = p.max h.1 := by
  rw [minEntropy_eq, neg_neg, rpow_logb two_pos (by simp) (by simpa using h.2 _ (List.max_mem _))]

theorem le_exp2_minEntropy {x : ℝ} (hx : x ∈ p) : x ≤ 2 ^ (-minEntropy p h) :=
  exp2_minEntropy h ▸ List.le_max_of_mem hx

theorem minEntropy_le (sum : p.sum = 1) : minEntropy p h ≤ logb 2 p.length := by
  have k : (0 : ℝ) < p.length := by exact_mod_cast List.length_pos_iff.2 h.1
  have := List.sum_le_length_nsmul p _ fun x hx => le_exp2_minEntropy h hx
  rw [le_logb_iff_rpow_le one_lt_two k]
  rwa [sum, nsmul_eq_mul, rpow_neg two_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)] at this

end

theorem minEntropy_uniform (k : ℕ) (h) : minEntropy (List.replicate k (1 / k : ℝ)) h = logb 2 k := by
  rw [minEntropy_eq, List.eq_of_mem_replicate (List.max_mem _), one_div, logb_inv, neg_neg]

/-! ## 3.1.4 Restart tests -/

section
variable {A : Type} [DecidableEq A] {r c : ℕ} (M : Vector (Vector A c) r) (i : Fin r) (j : Fin c)

omit [DecidableEq A] in
theorem datasets : (rowDataset M)[i * c + j]? = some M[i][j] ∧ (columnDataset M)[j * r + i]? = some M[i][j] := by
  have flat {r c : ℕ} (M : Vector (Vector A c) r) (i : Fin r) (j : Fin c) : M.flatten[i * c + j]? = some M[i][j] := by
    have : i * c + j < r * c := by nlinarith [i.isLt, j.isLt]
    rw [Vector.getElem?_eq_getElem this]
    simp [Nat.add_comm (i * c), Nat.add_mul_div_right _ _ j.pos, Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
  exact ⟨flat .., (flat ..).trans (by simp [columns])⟩

private theorem foldl_max (l : List ℕ) (b x : ℕ) : l.foldl max b ≤ x ↔ b ≤ x ∧ ∀ y ∈ l, y ≤ x := by
  induction l generalizing b <;> simp [*, and_assoc]

theorem highestCount_le (S : List A) (x : ℕ) : highestCount S ≤ x ↔ ∀ a, S.count a ≤ x := by
  simp only [highestCount, foldl_max, List.mem_map, List.mem_eraseDups, Nat.zero_le, true_and, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h a => if ha : a ∈ S then h a ha else by simp [List.count_eq_zero_of_not_mem ha], fun h a _ => h a⟩

theorem choose_eq {n j : ℕ} (h : j ≤ n) : choose n j = n.choose j := by
  have (m : ℕ) : factorial m = m.factorial := by
    induction m <;> simp_all [factorial, List.range_succ, Nat.factorial_succ, Nat.mul_comm]
  simp [choose, this, Nat.choose_eq_factorial_div_factorial h]

theorem binomial_eq {n j : ℕ} (h : j ≤ n) (p : ℝ) : binomial n p j = n.choose j * p ^ j * (1 - p) ^ (n - j) := by
  simp [binomial, choose_eq h]

theorem tail_eq (n x : ℕ) (p : ℝ) : tail n p x = ∑ j ∈ Icc x n, n.choose j * p ^ j * (1 - p) ^ (n - j) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range fun j =>
    n.choose (x + j) * p ^ (x + j) * (1 - p) ^ (n - (x + j)), Fin.sum_univ_def, List.sum_eq_foldl]
  simp only [tail, between, List.map_map, numeral_zero]
  congr 1
  exact List.map_congr_left fun j _ => binomial_eq (show x + j ≤ n by omega) p

theorem tail_antitone (n : ℕ) {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) : Antitone (tail n p) := fun x y e => by
  have := sub_nonneg.2 h.2; have := h.1
  simp only [tail_eq]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left e) fun _ _ _ => by positivity

private theorem all_max {P : ℕ → Prop} (l : List ℕ) (b : ℕ) (h : ∀ x y, x ≤ y → P y → P x) :
    P (l.foldl max b) ↔ P b ∧ ∀ y ∈ l, P y := by
  induction l generalizing b <;> simp only [*, List.foldl] <;> grind

/-- It is enough to test the experiment with the highest count. -/
theorem sanityCheck_iff (M : RestartMatrix A) {H : ℝ} (h : 0 ≤ H) :
    sanityCheck M H ↔ ∀ S, S ∈ M ∨ S ∈ columns M → 0.000005 ≤ tail 1000 (2 ^ (-H) : ℝ) (highestCount S.toList) := by
  have anti := tail_antitone 1000 (p := 2 ^ (-H)) ⟨by positivity, rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)⟩
  have down x y (e : x ≤ y) (h : 0.000005 ≤ tail 1000 (2 ^ (-H) : ℝ) y) := h.trans (anti e)
  have two x y := all_max [y] x down
  have α : ((5 : ℕ) / (1000000 : ℕ) : ℝ) = 0.000005 := by norm_num
  simp only [List.foldl] at two
  simp only [sanityCheck, Functions.exp2, ← Vector.foldl_toList, ite_eq_right_iff, not_lt,
    Bool.false_eq_true, imp_false, Vector.toList_map, or_imp, forall_and]
  erw [α]
  simp only [two, all_max _ _ down, List.mem_map, Vector.mem_toList_iff, List.mem_singleton, forall_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h => ⟨h.2.2, h.1.2⟩, fun h => have := down 0 _ (by simp) (h.1 M[0] (by simp)); ⟨⟨this, h.2⟩, this, h.1⟩⟩

theorem restartTests_bounds {M : RestartMatrix A} {H_I H_r H_c H : ℝ} (e : restartTests M H_I H_r H_c = some H)
    (h : 0 ≤ H_I) : H_I / 2 ≤ H ∧ H ≤ H_I := by
  simp only [restartTests] at e
  grind

end

/-! ## 3.1.5 Conditioning -/

section
variable {n_in n_out nw : ℕ} {h : ℝ} (pos : 0 < n_in) (hh : 0 ≤ h)

theorem Output_Entropy_eq : Output_Entropy n_in n_out nw h pos =
    let n : ℝ := min n_out nw
    let P := (1 - 2 ^ (-h)) / (2 ^ n_in - 1)
    (-logb 2 (max (2 ^ (n_in - n) * P + 2 ^ (-h)) ((2 ^ (n_in - n) + √(2 * n * 2 ^ (n_in - n) * log 2)) * P))) := by
  simp [Output_Entropy, Functions.exp2, Functions.log2, Functions.sqrt, Functions.ln]

include hh in
/-- The estimate is at most the entropy of the input, and at most the width. -/
theorem Output_Entropy_le : Output_Entropy n_in n_out nw h pos ≤ min h (min n_out nw) := by
  rw [Output_Entropy_eq]
  extract_lets n P
  have d : (0 : ℝ) < 2 ^ n_in - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two pos.ne')
  have u : (2 : ℝ) ^ (-h) ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hP : 1 - 2 ^ (-h) ≤ 2 ^ n_in * P := by
    rw [← mul_div_assoc, le_div_iff₀ d]; nlinarith
  have P0 : 0 ≤ P := div_nonneg (by linarith) d.le
  have v : (2 : ℝ) ^ (-n) ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by simp [n])
  have e : (2 : ℝ) ^ (n_in - n) = 2 ^ (-n) * 2 ^ n_in := by
    rw [sub_eq_neg_add, rpow_add two_pos, rpow_natCast]
  have h0 : (0 : ℝ) < 2 ^ (-h) := by positivity
  have n0 : (0 : ℝ) < 2 ^ (-n) := by positivity
  refine le_min ?_ ?_ <;> rw [neg_le, le_logb_iff_rpow_le one_lt_two (by positivity)] <;> refine le_max_of_le_left ?_
  · exact le_add_of_nonneg_left (by positivity)
  · rw [e]; nlinarith

/-- The estimate is below the entropy of the input, unless that is zero. -/
theorem Output_Entropy_lt (hh : 0 < h) : Output_Entropy n_in n_out nw h pos < h := by
  rw [Output_Entropy_eq]
  extract_lets n P
  have : 0 < P := div_pos (sub_pos.2 (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
    (sub_pos.2 (one_lt_pow₀ one_lt_two pos.ne'))
  rw [neg_lt, lt_logb_iff_rpow_lt one_lt_two (by positivity)]
  exact lt_max_of_lt_left (lt_add_of_pos_left _ (by positivity))

theorem h_truncated_example : h_truncated 6 8 (6 : ℝ) = 4.5 := by norm_num [h_truncated]

/-- A function that is not vetted is never credited with full entropy. -/
theorem h_nonVetted_le (h' : ℝ) : h_nonVetted n_in n_out nw h h' pos ≤ 0.999 * n_out :=
  ((min_le_right ..).trans (min_le_left ..)).trans_eq (by norm_num)

end

/-! ## D Guessing -/

/-- The expected work per success, with `p₁, p₂, …` numbered from 0. -/
noncomputable def W (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ range (k - 1), (j + 1) * p j + k * (1 - ∑ j ∈ range (k - 1), p j)) / ∑ j ∈ range k, p j

/-- The second form. -/
theorem W_eq (p : ℕ → ℝ) (k : ℕ) : W p k = (∑ i ∈ range k, (1 - ∑ j ∈ range i, p j)) / ∑ j ∈ range k, p j := by
  rcases k with _ | k
  · simp [W]
  rw [W, Nat.add_sub_cancel]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ _ (k + 1), ← ih, sum_range_succ, sum_range_succ]; push_cast; ring

theorem W_one (p : ℕ → ℝ) : W p 1 = 1 / p 0 := by simp [W]

theorem le_W {p : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (h0 : 0 < p 0) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ p 0)
    (sum : ∑ j ∈ range k, p j ≤ 1) : 1 / (2 * p 0) + 1 / 2 ≤ W p k := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have key : (∑ j ∈ range (k + 1), p j) * (2 - ∑ j ∈ range (k + 1), p j + p 0) ≤
      2 * p 0 * (∑ j ∈ range k, (j + 1) * p j + (k + 1) * (1 - ∑ j ∈ range k, p j)) := by
    induction k with
    | zero => simp; nlinarith
    | succ k ih =>
      have ⟨a, b⟩ := hp (k + 1)
      rw [sum_range_succ _ (k + 1)] at sum ⊢
      replace ih := ih (by omega) (by linarith)
      rw [sum_range_succ (fun j : ℕ => (j + 1) * p j), show ((k + 1 : ℕ) : ℝ) = k + 1 by simp]
      have e := sum_range_succ p k
      generalize ∑ j ∈ range (k + 1), p j = S at *
      have : 0 ≤ (p 0 - p (k + 1)) * (2 * (1 - S) - p (k + 1)) := mul_nonneg (by linarith) (by linarith)
      rw [show ∑ j ∈ range k, p j = S - p k by linarith] at ih
      nlinarith
  have S : 0 < ∑ j ∈ range (k + 1), p j := sum_pos' (fun j _ => (hp j).1) ⟨0, by simp, h0⟩
  rw [W, le_div_iff₀ S, Nat.add_sub_cancel, Nat.cast_succ, ← mul_le_mul_iff_right₀ (show 0 < 2 * p 0 by positivity)]
  refine le_trans ?_ key
  field_simp
  nlinarith

/-- The min-entropy exceeds the work of the best attack, in bits, by less than one. -/
theorem W_error {p : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (h0 : 0 < p 0) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ p 0)
    (sum : ∑ j ∈ range k, p j ≤ 1) (best : W p k ≤ W p 1) :
    0 ≤ -logb 2 (p 0) - logb 2 (W p k) ∧ -logb 2 (p 0) - logb 2 (W p k) ≤ 1 - logb 2 (p 0 + 1) := by
  have low : (p 0 + 1) / (2 * p 0) ≤ W p k := (le_W hk h0 hp sum).trans_eq' (by field_simp; ring)
  have a := logb_le_logb_of_le one_lt_two (by positivity) low
  have b := logb_le_logb_of_le one_lt_two (lt_of_lt_of_le (by positivity) low) best
  rw [logb_div (by positivity) (by positivity), logb_mul two_ne_zero h0.ne', logb_self_eq_one one_lt_two] at a
  rw [W_one, one_div, logb_inv] at b
  constructor <;> linarith

/-- The lower bound is sharp. -/
theorem W_uniform (M : ℕ) (h : M ≠ 0) : W (fun _ => 1 / M) M = 1 / (2 * (1 / M)) + 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have : ∑ j ∈ range m, (j + 1 : ℝ) = m * (m + 1) / 2 := by induction m <;> simp_all [sum_range_succ]; ring
  simp only [W, ← sum_mul, Nat.succ_sub_one, this, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
  field_simp; ring

end Standards.Sp80090b
