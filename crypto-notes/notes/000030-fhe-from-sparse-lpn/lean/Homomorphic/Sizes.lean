import Homomorphic.Construction

/-! # The sizes of the keys and of a ciphertext (Section 8.2) -/

set_option synthInstance.maxSize 4096

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real Shared

/-- Rounding `n` up to a power of two does not change what is `Õ(n ^ x)`. -/
theorem eventually_le_polylog {p : ℕ → ℕ} (poly : PolyBounded p) {x : ℝ} (nonneg : 0 ≤ x) :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ n : ℕ in atTop, p (Nat.clog 2 n) * ((2 : ℝ) ^ x) ^ Nat.clog 2 n ≤ (n : ℝ) ^ x * logb 2 n ^ c := by
  obtain ⟨a, bound⟩ := (poly.mul (.const ⌈(2 : ℝ) ^ x⌉₊)).exists_le_pow
  filter_upwards [eventually_ge_atTop (2 * a)] with c large
  filter_upwards [eventually_clog (eventually_ge_atTop 3), eventually_gt_atTop 0] with n three pos
  have rounded : ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (Nat.pow_clog_lt_mul one_lt_two pos).le
  generalize Nat.clog 2 n = r at *
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have hr : (3 : ℝ) ≤ r := by exact_mod_cast three
  have log := logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (Nat.two_pow_pos r)) rounded
  rw [logb_two_pow, logb_mul two_ne_zero hn.ne', logb_two_two] at log
  calc _ ≤ p r * ((2 : ℝ) ^ x * (n : ℝ) ^ x) := by
        rw [← two_pow_rpow, ← mul_rpow zero_le_two hn.le]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) rounded nonneg) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ x * (p r * 2 ^ x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (p r : ℝ) * 2 ^ x ≤ p r * ⌈(2 : ℝ) ^ x⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
    _ ≤ r ^ a := by exact_mod_cast bound r (by omega)
    _ ≤ (logb 2 n ^ 2) ^ a := pow_le_pow_left₀ r.cast_nonneg (by nlinarith) a
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) large

/-- An entry is a list of positions and a label. -/
theorem len_table_le (D : Shape) (ι : Type) [Fintype ι] (short : 2 * Fintype.card ι ≤ D.m) :
    len (Table D ι) ≤ (2 * D.M + 1) * (D.k * (1 + Nat.clog 2 D.n) + 1) * D.m := by
  simp only [len_prod, len_fun, len_option, len_fin, len_F2, Fintype.card_fin]
  generalize D.k * (1 + Nat.clog 2 D.n) = row
  nlinarith [Nat.mul_le_mul_right (D.M * row + 1) (show Fintype.card ι ≤ D.m by omega), Nat.zero_le (D.M * D.m)]

namespace Tuning
variable {T : Tuning}

/-- Every table has `Õ(n ^ (2 b))` bits. -/
theorem exists_table_size (poly : PolyBounded T.M) : ∃ p, PolyBounded p ∧ ∀ᶠ r in atTop, ∀ i (ι : Type) [Fintype ι],
    2 * Fintype.card ι ≤ (T.stage r i).m → len (Table (T.stage r i) ι) ≤ p r * ((2 : ℝ) ^ (2 * sampleExponent T.k T.μ)) ^ r := by
  have one := one_lt_sampleExponent T.three_le T.μ_lt_one
  set b := sampleExponent T.k T.μ
  set A := ⌈9 / (T.μ : ℝ)⌉₊
  refine ⟨fun r => (2 * T.M r + 1) * (T.k * (1 + 3 * r) + 1) * ((2 * r) ^ A) ^ ⌈b⌉₊, by fun_prop, ?_⟩
  filter_upwards [T.few_stages] with r few i ι _ short
  have dimension : (T.stage r i).n ≤ (2 * r) ^ A * 2 ^ (r * 2) :=
    calc _ ≤ 2 ^ (r + (r + A * Nat.clog 2 r)) := Nat.pow_le_pow_right two_pos (Nat.add_le_add_left (Nat.sub_le _ i) r)
      _ = (2 ^ Nat.clog 2 r) ^ A * 2 ^ (r * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two (by omega)).le A)
  have rows : (T.stage r i).m ≤ (((2 * r) ^ A : ℕ) : ℝ) ^ ⌈b⌉₊ * ((2 : ℝ) ^ (2 * b)) ^ r := by
    refine (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) b)).trans
      ((rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 dimension) (by linarith)).trans ?_)
    rw [Nat.cast_mul, mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), two_pow_rpow, two_mul b, rpow_add two_pos, ← sq, pow_mul',
      ← rpow_natCast _ ⌈b⌉₊]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.pow_pos (by omega))) (Nat.le_ceil b))
      (by positivity)
  have entries : len (Table (T.stage r i) ι) ≤ (2 * T.M r + 1) * (T.k * (1 + 3 * r) + 1) * (T.stage r i).m :=
    (len_table_le _ ι short).trans (Nat.mul_le_mul_right _ (by simp only [stage, shape, Nat.clog_pow 2 _ one_lt_two]; gcongr; omega))
  refine (Nat.cast_le.2 entries).trans ?_
  rw [Nat.cast_mul _ (T.stage r i).m, Nat.cast_mul _ (_ ^ _), Nat.cast_pow _ ⌈b⌉₊, mul_assoc]
  exact mul_le_mul_of_nonneg_left rows (Nat.cast_nonneg _)

namespace Construction
variable (C : T.Construction) (poly : PolyBounded T.M)
include poly

theorem cipherLength_le : ∃ p, PolyBounded p ∧ ∀ᶠ n in atTop, C.E.cipherLength n ≤ p (Nat.clog 2 n) * T.y ^ Nat.clog 2 n := by
  refine ⟨fun r => 1 + T.M r * (T.M r * (2 ^ 22 * r ^ 7 * (1 + r)) + 1), by fun_prop, ?_⟩
  filter_upwards [eventually_clog (eventually_ge_atTop 1)] with n pos
  simp only [C.implements.cipherLength, len_prod, len_fun, len_option, len_fin, len_F2, Fintype.card_fin]
  simp only [base, stage_last, shape, Nat.clog_pow 2 _ one_lt_two]
  generalize Nat.clog 2 n = r at *
  have one := one_le_pow₀ (n := r) T.one_le_y
  have weight : _ ≤ _ * T.y ^ r := weightBound_le T.μ_pos pos
  calc _ ≤ T.y ^ r + T.M r * (T.M r * (2 ^ 22 * r ^ 7 * T.y ^ r * (1 + r)) + T.y ^ r) := by push_cast; gcongr
    _ = _ := by push_cast; ring

omit poly in
theorem secretLength_eq (n : ℕ) : C.E.secretLength n = 2 * T.M (Nat.clog 2 n) ^ 2 * 2 ^ Nat.clog 2 n := by
  simp only [C.implements.secretLength, len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin]
  simp only [base, stage_last, shape]
  ring

theorem publicLength_le : ∃ p, PolyBounded p ∧ ∀ᶠ n in atTop, ∀ d : ℕ, 1 ≤ d →
    C.E.publicLength n d ≤ d * (p (Nat.clog 2 n) * ((2 : ℝ) ^ (2 * sampleExponent T.k T.μ)) ^ Nat.clog 2 n) := by
  obtain ⟨p, _, table⟩ := exists_table_size poly
  refine ⟨fun r => T.M r * (1 + C.c * (T.M r + 1) * (1 + T.I r)) * p r, by unfold I; fun_prop, ?_⟩
  filter_upwards [eventually_clog (table.and T.shortMessages)] with n ⟨table, short⟩ d pos
  have gates : (C.w n : ℝ) ≤ C.c * (T.M (Nat.clog 2 n) + 1) := by exact_mod_cast C.linear n
  rw [C.implements.publicLength, len_prod, len_fun, len_fun, len_fun, len_fun, len_prod (α := Table _ _), len_pi]
  simp only [Fintype.card_fin]
  set r := Nat.clog 2 n
  generalize hB : p r * ((2 : ℝ) ^ (2 * sampleExponent T.k T.μ)) ^ r = B at table
  have sender := table (T.I r) (Fin (T.stage r (T.I r)).L) (by simpa using short.sender)
  have product := table 0 (Monomial (T.stage r (T.I r))) (by simpa [sq] using short.product)
  have changes := Finset.sum_le_sum (s := .univ) fun (i : Fin (T.I r)) _ =>
    table (i + 1) (Variable (T.stage r i)) (by simpa using short.change i i.2)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Nat.cast_sum] at changes
  have nonneg : 0 ≤ B := (Nat.cast_nonneg _).trans sender
  replace sender := sender.trans (le_mul_of_one_le_left nonneg (Nat.one_le_cast.2 pos))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  calc _ ≤ T.M r * (d * B) + d * (T.M r * (C.c * (T.M r + 1) * (B + T.I r * B))) := by gcongr
    _ = _ := by rw [← hB]; ring

/-- With polylogarithmically many blocks and copies, the scheme has the sizes of Theorem 3.1. -/
theorem hasSizes : C.E.HasSizes T.μ (2 * sampleExponent T.k T.μ) := by
  have := one_lt_sampleExponent T.three_le T.μ_lt_one
  obtain ⟨p, hp, cipher⟩ := C.cipherLength_le poly
  obtain ⟨q, hq, key⟩ := C.publicLength_le poly
  obtain ⟨c, first, second, third⟩ := ((eventually_le_polylog hp (x := T.μ) (by exact_mod_cast T.μ_pos.le)).and <|
    (eventually_le_polylog (p := fun r => 2 * T.M r ^ 2) (by fun_prop) zero_le_one).and <|
      eventually_le_polylog hq (x := 2 * sampleExponent T.k T.μ) (by linarith)).exists
  refine ⟨c, ?_⟩
  filter_upwards [cipher, key, first, second, third] with n cipher key first second third
  exact ⟨cipher.trans first, by simpa [secretLength_eq] using second, fun d pos =>
    (key d pos).trans ((mul_le_mul_of_nonneg_left third d.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)⟩

end Construction
end Tuning
end Homomorphic
