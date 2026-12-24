import Standards.Sp80090c
import Theorems.Sp80090b.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Counting entropy, and full entropy from 64 more bits than are extracted. -/
namespace Standards.Sp80090c
open Sp80090b Real Method

theorem entropy_eq (m : Method) (outputs : List (Output ℝ)) :
    entropy m outputs = (outputs.map fun o => if o.physical ∨ m = Method_2 then o.ES_entropy else 0).sum := by
  rw [entropy, numeral_zero, ← List.sum_eq_foldl]
  induction outputs with
  | nil => rfl
  | cons o l ih => by_cases h : m.counts o.physical <;> simp_all [Method.counts]

/-- 2.6, item 7. -/
theorem entropy_one_source (m : Method) (outputs : List (Output ℝ)) (ES_len : ℕ) (ES_entropy : ℝ)
    (h : ∀ o ∈ outputs, m.counts o.physical ∧ o.ES_entropy = ES_entropy ∧ len(o.bits) = ES_len) :
    entropy m outputs = outputs.length * ES_entropy ∧ len(outputs.flatMap (·.bits)) = outputs.length * ES_len := by
  rw [entropy_eq, List.length_flatMap, List.map_congr_left (g := fun _ => ES_entropy),
    List.map_congr_left (g := fun _ => ES_len) fun o ho => (h o ho).2.2]
  · simp
  · exact fun o ho => by have := h o ho; simp_all [Method.counts]

/-- What the process provides is at least as long as the request, if no output has more entropy than bits. -/
theorem provided_length {n : ℕ} {m : Method} {outputs : List (Output ℝ)} {X} (e : provided n m outputs = some X)
    (h : ∀ o ∈ outputs, o.ES_entropy ≤ len(o.bits)) : n ≤ len(X) := by
  simp only [provided, Option.ite_none_right_eq_some, Option.some.injEq, entropy_eq] at e
  have : (n : ℝ) ≤ (outputs.map fun o => (len(o.bits) : ℝ)).sum :=
    e.1.trans (List.sum_le_sum fun o ho => by split; exacts [h o ho, by positivity])
  rw [← e.2, List.length_flatMap, ← Nat.cast_le (α := ℝ), Nat.cast_list_sum, List.map_map]
  exact this

/-- 5.2.1, item 1a: if all outputs are counted and have as much entropy as bits, so has each run of them. -/
theorem entropy_full (m : Method) (outputs : List (Output ℝ))
    (h : ∀ o ∈ outputs, m.counts o.physical ∧ o.ES_entropy = len(o.bits)) :
    entropy m outputs = len(outputs.flatMap (·.bits)) := by
  rw [entropy_eq, List.length_flatMap, Nat.cast_list_sum, List.map_map]
  exact congrArg _ (List.map_congr_left fun o ho => by have := h o ho; simp_all [Method.counts])

/-- Otherwise the leftmost bits can be those that are not counted. -/
theorem leftmost_uncounted (X Y : Bits) :
    provided len(Y) Method_1 [⟨false, (len(X) : ℝ), X⟩, ⟨true, len(Y), Y⟩] = some (X ++ Y) := by
  simp [provided, entropy_eq]

/-- 2.6, items 9 and 11: with `n + 64` bits of entropy in the input, the estimate of SP 800-90B for an output of `n` bits is
full entropy. -/
theorem fullEntropy_conditioned {n n_in nw : ℕ} {h : ℝ} (hn : 128 ≤ n ∧ n ≤ nw) (hh : n + 64 ≤ h ∧ h ≤ n_in) (pos) :
    FullEntropy n (Output_Entropy n_in n nw h pos) := by
  have n128 : (128 : ℝ) ≤ n := by exact_mod_cast hn.1
  have l2 := log_two_gt_d9
  rw [FullEntropy, Output_Entropy_eq, numeral_one, min_eq_left (by exact_mod_cast hn.2)]
  extract_lets m P
  change (1 - 1 / 2 ^ 32) * m ≤ _
  -- With y = n ln 2, t = 2⁻ⁿ and M = 2^(n_in - n), both ψ and ω are at most t (1 + y / 2³²).
  obtain ⟨y, hy⟩ : ∃ y, y = m * log 2 := ⟨_, rfl⟩
  have y64 : 64 ≤ y := by simp only [hy, m]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = (2 : ℝ) ^ (n_in - m) := ⟨_, rfl⟩
  have t0 : (0 : ℝ) < 2 ^ (-m) := by positivity
  have M64 : 2 ^ 64 ≤ M := hM ▸ (rpow_natCast 2 64).symm.trans_le
    (rpow_le_rpow_of_exponent_le one_le_two (by simp only [m]; push_cast; linarith))
  have high : (2 : ℝ) ^ (-h) ≤ 2 ^ (-m) / 2 ^ 64 := by
    rw [← rpow_natCast, ← rpow_sub two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by simp only [m]; push_cast; linarith)
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ n_in := pow_le_pow_right₀ one_le_two (by exact_mod_cast (by linarith : (64 : ℝ) ≤ n_in))
  have h0 : (0 : ℝ) < 2 ^ (-h) := by positivity
  have h1 : (2 : ℝ) ^ (-h) ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have P0 : 0 ≤ P := div_nonneg (by linarith) (by linarith)
  have low : M * P ≤ 2 ^ (-m) * (1 + 1 / 2 ^ 32) := by
    rw [hM, sub_eq_neg_add, rpow_add two_pos, rpow_natCast, mul_assoc, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have root : √(2 * m * M * log 2) ≤ M * (y / 2 / 2 ^ 32) := by
    rw [sqrt_le_left (by positivity), show 2 * m * M * log 2 = M * (2 * y) by rw [hy]; ring, mul_pow, sq M, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) M64)
    have : 2 ^ 64 * (y / 2 / 2 ^ 32) ^ 2 ≤ M * (y / 2 / 2 ^ 32) ^ 2 := by gcongr
    nlinarith
  have target : 2 ^ (-m) * (1 + y / 2 ^ 32) ≤ (2 : ℝ) ^ (-((1 - 1 / 2 ^ 32) * m)) := by
    rw [show -((1 - 1 / 2 ^ 32) * m) = -m + m / 2 ^ 32 by ring, rpow_add two_pos, rpow_def_of_pos two_pos (m / _)]
    gcongr
    exact (add_comm ..).trans_le ((add_one_le_exp _).trans_eq (by rw [hy]; ring_nf))
  rw [← hM, le_neg, logb_le_iff_le_rpow one_lt_two (by positivity)]
  refine max_le (le_trans ?_ target) (le_trans ?_ target)
  · nlinarith
  · have : (M + √(2 * m * M * log 2)) * P ≤ M * P * (1 + y / 2 / 2 ^ 32) := by nlinarith
    have : M * P * (1 + y / 2 / 2 ^ 32) ≤ 2 ^ (-m) * (1 + 1 / 2 ^ 32) * (1 + y / 2 / 2 ^ 32) := by gcongr
    nlinarith

end Standards.Sp80090c
