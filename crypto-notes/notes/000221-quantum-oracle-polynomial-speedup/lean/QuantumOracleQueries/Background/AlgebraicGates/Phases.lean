import QuantumOracleQueries.Background.AlgebraicGates.Numbers
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# A small number is an average of powers of `i`

Half of the terms are `±1`, in the proportion that gives the real part. The other half are `±i` and give the imaginary part.
-/

noncomputable section
namespace QuantumOracleQueries.BlockEncoding
open Complexity Finset
open Complex (I)

variable {M : ℕ}

/-- Half the average of `M` signs, of which a fraction `t + 1/2` are positive. -/
def halfMeanSign (M : ℕ) (t : ℚ) : ℝ := (∑ j : Fin M, if (j.val : ℚ) < M * (t + 1 / 2) then 1 else -1) / (2 * M)

theorem halfMeanSign_eq (hM : 0 < M) (t : ℚ) : halfMeanSign M t = (min M ⌈(M * (t + 1 / 2) : ℝ)⌉₊ : ℕ) / M - 1 / 2 := by
  have sign (j c : ℕ) : (if j < c then 1 else -1 : ℝ) = 2 * (if j < c then 1 else 0) - 1 := by split_ifs <;> norm_num
  have below (j : ℕ) : (j : ℚ) < M * (t + 1 / 2) ↔ j < ⌈(M * (t + 1 / 2) : ℝ)⌉₊ := by
    rw [Nat.lt_ceil, ← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl
  have : (M : ℝ) ≠ 0 := by positivity
  simp only [halfMeanSign, below, sign, sum_sub_distrib, ← mul_sum, sum_boole, Fin.card_filter_val_lt, sum_const, card_fin,
    nsmul_eq_mul]
  field_simp

/-- It is `t`, up to rounding. -/
theorem abs_halfMeanSign_sub_le (hM : 0 < M) (t : ℚ) {x : ℝ} (small : |x| ≤ 1 / 2) :
    |halfMeanSign M t - x| ≤ |t - x| + 1 / M := by
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨hx, hx'⟩ := abs_le.1 small
  obtain ⟨ht, ht'⟩ := abs_le.1 (le_refl |t - x|)
  generalize |t - x| = d at ht ht'
  have lower : x + 1 / 2 - d ≤ (min M ⌈(M * (t + 1 / 2) : ℝ)⌉₊ : ℕ) / M := by
    rw [le_div_iff₀' pos, Nat.cast_min]
    exact le_min (mul_le_of_le_one_right pos.le (by linarith))
      ((mul_le_mul_of_nonneg_left (by linarith) pos.le).trans (Nat.le_ceil _))
  have upper : (min M ⌈(M * (t + 1 / 2) : ℝ)⌉₊ : ℕ) / M - 1 / (M : ℝ) ≤ x + 1 / 2 + d := by
    rw [← sub_div, div_le_iff₀' pos, sub_le_iff_le_add]
    refine le_trans ?_ (Nat.ceil_lt_add_one (mul_nonneg pos.le (by linarith))).le
    exact Nat.cast_le.2 ((min_le_right _ _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left (by linarith) pos.le)))
  rw [halfMeanSign_eq hM]
  exact abs_le.2 ⟨by linarith [one_div_pos.2 pos], by linarith⟩

/-- The exponent of `i` in one of the `2 M` terms whose average is about `x + i y`. -/
def exponent (M : ℕ) (x y : ℚ) (term : Bool × Fin M) : ℕ :=
  if term.1 then (if (term.2.val : ℚ) < M * (y + 1 / 2) then 1 else 3) else if (term.2.val : ℚ) < M * (x + 1 / 2) then 0 else 2

theorem mean_phase_eq (x y : ℚ) :
    (∑ term, I ^ exponent M x y term) / (2 * M) = halfMeanSign M x + halfMeanSign M y * I := by
  have pair (j : Fin M) : I ^ exponent M x y (true, j) + I ^ exponent M x y (false, j) =
      (if (j.val : ℚ) < M * (x + 1 / 2) then 1 else -1 : ℝ) + (if (j.val : ℚ) < M * (y + 1 / 2) then 1 else -1 : ℝ) * I := by
    simp only [exponent, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> simp [pow_succ, add_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, pair, halfMeanSign]
  rw [sum_add_distrib, ← sum_mul]
  push_cast
  ring

/-- If `x + i y` is near a small number `z`, then so is the average of the terms. -/
theorem norm_mean_phase_sub_le (hM : 0 < M) (x y : ℚ) {z : ℂ} (small : ‖z‖ ≤ 1 / 2) :
    ‖(∑ term, I ^ exponent M x y term) / (2 * M) - z‖ ≤ 2 * (‖⟨x, y⟩ - z‖ + 1 / M) := by
  have re := abs_halfMeanSign_sub_le hM x ((Complex.abs_re_le_norm z).trans small)
  have im := abs_halfMeanSign_sub_le hM y ((Complex.abs_im_le_norm z).trans small)
  have re' : |x - z.re| ≤ ‖⟨x, y⟩ - z‖ := Complex.abs_re_le_norm (⟨x, y⟩ - z)
  have im' : |y - z.im| ≤ ‖⟨x, y⟩ - z‖ := Complex.abs_im_le_norm (⟨x, y⟩ - z)
  have parts : ‖halfMeanSign M x + halfMeanSign M y * I - z‖ ≤ |halfMeanSign M x - z.re| + |halfMeanSign M y - z.im| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (halfMeanSign M x + halfMeanSign M y * I - z)
  rw [mean_phase_eq]
  linarith

/-- The number of bits that name a term, when the error is to be `O(1 / D)`. -/
def termBits (D : ℕ) : ℕ := Nat.log 2 (D + 1) + 2

theorem ptime_termBits : PTime enc termBits := by unfold termBits; ptime

/-- **A small number that can be approximated in polynomial time is nearly an average of efficiently computed phases.** -/
theorem exists_phases {z : ℂ} (h : PolyTimeNumber z) (small : ‖z‖ ≤ 1 / 2) :
    ∃ φ : ∀ D, (Fin (termBits D) → Bool) → ℕ, PTime (ext enc fun D => Fin (termBits D) → Bool) (fun p => φ p.1 p.2) ∧
      Approaches (fun D => (∑ r, I ^ φ D r) / 2 ^ termBits D) z := by
  obtain ⟨w, ⟨x, y, hx, hy, hw⟩, approaches⟩ := h
  obtain ⟨C, near⟩ := approaches_iff.1 approaches
  have short : PBound enc fun D : ℕ => 2 ^ Nat.log 2 (D + 1) :=
    (PTime.pbound (by ptime)).of_le fun D => Nat.pow_log_le_self 2 D.add_one_ne_zero
  obtain ⟨M, hM, large, twice⟩ : ∃ M : ℕ → ℕ, PTime enc M ∧ (∀ D, D + 1 ≤ M D) ∧ ∀ D, 2 ^ termBits D = 2 * M D :=
    ⟨fun D => 2 * 2 ^ Nat.log 2 (D + 1), by polytime,
      fun D => by have := Nat.lt_pow_succ_log_self one_lt_two (D + 1); rw [Nat.pow_succ] at this; dsimp only; omega,
      fun D => by rw [termBits]; ring⟩
  have strings : Listed enc fun D => Fin (termBits D) → Bool :=
    .words ptime_termBits (by simp only [twice]; exact PTime.pbound (by ptime))
  obtain ⟨term, hterm⟩ := strings.exists_equiv (κ := fun D => Bool × Fin (M D)) (by ptime) fun D => by simp [twice]
  replace hterm := hterm.unlam
  refine ⟨fun D r => exponent (M D) (x D) (y D) (term D r), by polytime, approaches_iff.2 ⟨2 * (C + 1), fun D => ?_⟩⟩
  have size : (2 : ℂ) ^ termBits D = 2 * M D := by exact_mod_cast twice D
  have fine : 1 / (M D : ℝ) ≤ 1 / (D + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large D)
  have close := norm_mean_phase_sub_le (M := M D) (by linarith [large D]) (x D) (y D) small
  dsimp only
  rw [(term D).sum_comp fun t => I ^ exponent (M D) (x D) (y D) t, size, mul_div_assoc, add_div]
  rw [← hw] at close
  linarith [near D]

end QuantumOracleQueries.BlockEncoding
