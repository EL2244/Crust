import Nechiporuk.Statements
import Shared.LinearAlgebra.Logb

/-!
# The two rates, in terms of m = 2^b and b

The look-up has n = 3mb + b variables. So n^(3/2) / √(log n) is of order m · b√m, and n^(3/2) / log n is of order m · √(mb).
-/

noncomputable section

namespace Nechiporuk.Storage

open Real

variable {b : ℕ}

theorem numVariables_storageAccess (b : ℕ) : numVariables (storageAccess b) = 3 * 2 ^ b * b + b := by
  let words : StorageWord b ≃ Option (Word b ⊕ Word b ⊕ Word b) :=
    { toFun w := w.casesOn none (some <| .inl ·) (some <| .inr <| .inl ·) (some <| .inr <| .inr ·)
      invFun w := w.elim .address (Sum.elim .u (Sum.elim .v .table))
      left_inv := by rintro ⟨⟩ <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [numVariables, Fintype.card_prod, Fintype.card_congr words]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Within a factor of two, √n is √m √b and √(log n) is √b. -/
private theorem roots (pos : 0 < b) {n : ℝ} (hn : n = numVariables (storageAccess b)) :
    √n ∈ Set.Icc (√(2 ^ b) * √b) (2 * (√(2 ^ b) * √b)) ∧ √(logb 2 n) ∈ Set.Icc (√b) (2 * √b) := by
  have root {x y : ℝ} (lower : y ≤ x) (upper : x ≤ 2 ^ 2 * y) : √x ∈ Set.Icc (√y) (2 * √y) :=
    ⟨sqrt_le_sqrt lower, (sqrt_le_sqrt upper).trans_eq (by rw [sqrt_mul (by norm_num), sqrt_sq zero_le_two])⟩
  rw [numVariables_storageAccess] at hn
  push_cast at hn
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast pos
  have bm : (b : ℝ) ≤ 2 ^ b := by exact_mod_cast b.lt_two_pow_self.le
  have lower : 2 ^ b * b ≤ n := by nlinarith
  have upper : n ≤ 2 ^ 2 * (2 ^ b * b) := by nlinarith
  refine ⟨sqrt_mul (x := 2 ^ b) (by positivity) b ▸ root lower upper, root ?_ ?_⟩
  · exact (logb_two_two_pow b).ge.trans (logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith))
  · calc logb 2 n ≤ logb 2 (2 ^ (2 + (b + b))) :=
          logb_le_logb_of_le one_lt_two (by nlinarith) (upper.trans (by rw [pow_add, pow_add]; gcongr))
      _ ≤ _ := by rw [logb_two_two_pow]; push_cast; linarith

theorem rates (pos : 0 < b) :
    let n := numVariables (storageAccess b)
    (2 ^ b * (b * √(2 ^ b)) / 2 ≤ improvedRate n ∧ improvedRate n ≤ 8 * (2 ^ b * (b * √(2 ^ b)))) ∧
    (2 ^ b * √(2 ^ b * b) / 4 ≤ nechiporukRate n ∧ nechiporukRate n ≤ 8 * (2 ^ b * √(2 ^ b * b))) := by
  intro n
  obtain ⟨⟨n_ge, n_le⟩, log_ge, log_le⟩ := roots pos (n := n) rfl
  have s0 : 0 < √(2 ^ b) := by positivity
  have r0 : 0 < √b := sqrt_pos.2 (by exact_mod_cast pos)
  have log0 : 0 < √(logb 2 n) := r0.trans_le log_ge
  have m_eq : (2 : ℝ) ^ b = √(2 ^ b) ^ 2 := (sq_sqrt (by positivity)).symm
  have b_eq : (b : ℝ) = √b ^ 2 := (sq_sqrt b.cast_nonneg).symm
  have power : (n : ℝ) ^ (3 / 2 : ℝ) = √n ^ 3 := by rw [rpow_div_two_eq_sqrt _ n.cast_nonneg]; norm_cast
  have nechiporuk : nechiporukRate n = √n ^ 3 / √(logb 2 n) ^ 2 := by
    rw [nechiporukRate, power, sq_sqrt (sqrt_pos.1 log0).le]
  rw [nechiporuk, improvedRate, power, sqrt_mul (by positivity)]
  generalize √(2 ^ b) = s, √b = r at *
  rw [m_eq, b_eq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · calc _ = (s * r) ^ 3 / (2 * r) := by field_simp
      _ ≤ _ := by gcongr
  · calc _ ≤ (2 * (s * r)) ^ 3 / r := by gcongr
      _ = _ := by field_simp; norm_num
  · calc _ = (s * r) ^ 3 / (2 * r) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ (2 * (s * r)) ^ 3 / r ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num

/-- The `b` bits can be split so that `k` trees on the first part have about as many leaves as one tree on the second. -/
theorem exists_balanced_split {k : ℕ} (pos : 0 < k) (le : k ≤ 2 ^ b) :
    ∃ a c : ℕ, a + c = b ∧ k * 2 ^ a ≤ √(2 ^ b * k) ∧ √(2 ^ b * k) ≤ 2 ^ c ∧ 2 ^ c ≤ 2 * √(2 ^ b * k) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast pos
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast pos
  have km : (k : ℝ) ≤ 2 ^ b := by exact_mod_cast le
  have square := mul_self_sqrt (x := 2 ^ b * k) (by positivity)
  have kw : k ≤ √(2 ^ b * k) := le_sqrt_of_sq_le (by nlinarith)
  have wm : √(2 ^ b * k) ≤ 2 ^ b := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  generalize √(2 ^ b * k) = w at *
  obtain ⟨a, lower, upper⟩ := exists_nat_pow_near ((one_le_div k0).2 kw) one_lt_two
  rw [le_div_iff₀' k0] at lower
  rw [div_lt_iff₀' k0, pow_succ] at upper
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le <| (pow_le_pow_iff_right₀ one_lt_two).1 <|
    (le_mul_of_one_le_left (by positivity) k1).trans (lower.trans wm)
  rw [pow_add] at square
  have w0 := k0.trans_le kw
  have c0 : (0 : ℝ) < 2 ^ c := by positivity
  refine ⟨a, c, rfl, lower, le_of_mul_le_mul_right ?_ w0, le_of_mul_le_mul_right ?_ w0⟩
  · linarith [mul_le_mul_of_nonneg_right lower c0.le]
  · linarith [mul_lt_mul_of_pos_right upper c0]

end Nechiporuk.Storage
