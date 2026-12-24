import MaxCutOneWay.Background.Exponential
import MaxCutOneWay.Function.Parameters
import Shared.LinearAlgebra.Numerical

/-!
# Letting the number of parts grow

The `N` vertices are divided into `k ≈ N / (C log N)` sets, so that a set has `B ≈ N ^ C` assignments and
`B ^ k ≈ 2 ^ N`. Everything that is a power `B ^ θ` for each set therefore comes to `2 ^ (θ N)` in all. This gives
`2 ^ (σ N)` cuts in a piece, `2 ^ ((1 - σ) N)` pieces and `2 ^ (N / C)` retries, while the tables stay polynomial.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- The number `ν` of vertices in a set. -/
def setSize (C N : ℕ) : ℕ := C * Nat.clog 2 (max N 2)

/-- The constants for which the parameters make sense. -/
class CutConstants (σ : ℚ) (C : ℕ) : Prop where
  nonneg : 0 ≤ σ
  le_one : σ ≤ 1
  pos : 0 < C

theorem setSize_pos {C : ℕ} (pos : 0 < C) (N : ℕ) : 0 < setSize C N :=
  Nat.mul_pos pos (Nat.clog_pos one_lt_two (by omega))

namespace cutParameters
variable (σ : ℚ) (C : ℕ)

theorem pow_le_B (N : ℕ) : max N 2 ^ C ≤ (cutParameters σ C N).B :=
  (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) C).trans (pow_mul' ..).ge

theorem B_le_pow (N : ℕ) : (cutParameters σ C N).B ≤ (2 * max N 2) ^ C :=
  (pow_mul' ..).le.trans (Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two (by omega)).le C)

theorem B_rpow (N : ℕ) (θ : ℝ) : ((cutParameters σ C N).B : ℝ) ^ θ = 2 ^ (θ * setSize C N) :=
  Exponential.scale_rpow θ (setSize C N)

/-- With `2 N` copies, Yao's amplification works down to the success probability `2 ^ (-N / 4)`. -/
theorem enough_copies (N : ℕ) : (7 / 8 : ℝ) ^ (cutParameters σ C N).copies ≤ exponential (-(1 / 4)) N := by
  have base : (7 / 8 : ℝ) ^ 2 ≤ 2 ^ (-(1 / 4) : ℝ) := by numerical
  calc (7 / 8 : ℝ) ^ (2 * max N 2) ≤ (7 / 8) ^ (2 * N) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ (2 ^ (-(1 / 4) : ℝ)) ^ N := (pow_mul ..).trans_le (pow_le_pow_left₀ (by positivity) base N)
    _ = _ := by rw [exponential, Real.rpow_mul zero_le_two, Real.rpow_natCast]

variable [range : CutConstants σ C]

theorem k_eq (N : ℕ) : (cutParameters σ C N).k = 3 * ((max N 2 + 3 * setSize C N - 1) / (3 * setSize C N)) := by
  have pos := Nat.mul_pos three_pos (setSize_pos range.pos N)
  refine congrArg (3 * ·) (eq_of_forall_ge_iff fun i => Nat.ceil_le.trans ?_)
  show ((max N 2 : ℕ) : ℚ) / (3 * setSize C N) ≤ i ↔ _
  rw [div_le_iff₀' (by exact_mod_cast pos), Nat.div_le_iff_le_mul_add_pred pos]
  exact Iff.trans (b := max N 2 ≤ 3 * setSize C N * i) (by exact_mod_cast Iff.rfl) (by omega)

/-- The sets cover the vertices, with little to spare. -/
theorem covers (N : ℕ) : max N 2 ≤ (cutParameters σ C N).k * setSize C N ∧
    (cutParameters σ C N).k * setSize C N < max N 2 + 3 * setSize C N := by
  have := Nat.div_add_mod (max N 2 + 3 * setSize C N - 1) (3 * setSize C N)
  have := Nat.mod_lt (max N 2 + 3 * setSize C N - 1) (Nat.mul_pos three_pos (setSize_pos range.pos N))
  rw [k_eq, mul_right_comm]
  omega

theorem k_le : ∀ᶠ N in atTop, (cutParameters σ C N).k ≤ N := (eventually_ge_atTop 6).mono fun N six => by
  have two : 2 ≤ setSize C N := le_trans ((Nat.lt_clog_iff_pow_lt one_lt_two).2 (show 2 ^ 1 < max N 2 by omega))
    (Nat.le_mul_of_pos_left _ range.pos)
  have := Nat.mul_le_mul_left ((cutParameters σ C N).k - 3) two
  have := Nat.sub_mul (cutParameters σ C N).k 3 (setSize C N)
  have := (covers σ C N).2
  omega

theorem a_mul_b (N : ℕ) : (cutParameters σ C N).a * (cutParameters σ C N).b = 2 ^ setSize C N :=
  Nat.div_mul_cancel (pow_dvd_pow 2 (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) range.le_one)))

/-- Up to a factor of two, `b = B ^ σ`. -/
theorem b_near (N : ℕ) : ((cutParameters σ C N).b : ℝ) ≤ ((cutParameters σ C N).B : ℝ) ^ (σ : ℝ) ∧
    ((cutParameters σ C N).B : ℝ) ^ (σ : ℝ) ≤ 2 * (cutParameters σ C N).b := by
  rw [B_rpow]
  exact two_pow_floor_near range.nonneg (setSize C N)

theorem a_le (N : ℕ) : ((cutParameters σ C N).a : ℝ) ≤ 2 * ((cutParameters σ C N).B : ℝ) ^ (1 - σ : ℝ) := by
  have pos : (0 : ℝ) < (cutParameters σ C N).B := Nat.cast_pos.2 (Nat.two_pow_pos _)
  have product : ((cutParameters σ C N).a : ℝ) * (cutParameters σ C N).b = (cutParameters σ C N).B :=
    (Nat.cast_mul ..).symm.trans (congrArg Nat.cast (a_mul_b σ C N))
  rw [Real.rpow_sub pos, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos pos _)]
  linarith [mul_le_mul_of_nonneg_left (b_near σ C N).2 (cutParameters σ C N).a.cast_nonneg]

theorem le_B (N : ℕ) : max N 2 ≤ (cutParameters σ C N).B := (Nat.le_self_pow range.pos.ne' _).trans (pow_le_B σ C N)

/-- A factor `N` is only the power `1 / C` of `B`. This is why `C` is large. -/
theorem le_root_B (N : ℕ) : ((max N 2 : ℕ) : ℝ) ≤ ((cutParameters σ C N).B : ℝ) ^ (1 / C : ℝ) := by
  rw [← Real.pow_rpow_inv_natCast (max N 2).cast_nonneg range.pos.ne', one_div, ← Nat.cast_pow]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (pow_le_B σ C N)) (inv_nonneg.2 C.cast_nonneg)

/-- A carry is less than `K ≤ N ^ 2`. -/
theorem choose_le_rpow :
    ∀ᶠ N in atTop, ((cutParameters σ C N).k.choose 2 : ℝ) ≤ ((cutParameters σ C N).B : ℝ) ^ (2 / C : ℝ) :=
  (k_le σ C).mono fun N le =>
    calc _ ≤ ((max N 2 ^ 2 : ℕ) : ℝ) := by grw [Nat.choose_le_pow, le, ← le_max_left]
      _ ≤ (((cutParameters σ C N).B : ℝ) ^ (1 / C : ℝ)) ^ 2 := by grw [Nat.cast_pow, le_root_B σ C N]
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; ring_nf

instance (N : ℕ) : (cutParameters σ C N).Valid where
  thirds := ⟨_, rfl⟩
  three_le := Nat.le_of_dvd (Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) (covers σ C N).1)) ⟨_, rfl⟩
  a_pos := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_eq (a_mul_b σ C N).symm)
  base := (le_max_right ..).trans (le_B σ C N)
  copies_pos := show 0 < 2 * max N 2 by omega

/-! ## The exponents -/

open Exponential

instance small_B : Small fun N => (cutParameters σ C N).B := .of_le (fun N => (2 * max N 2) ^ C) (B_le_pow σ C)

/-- **A factor of `O(B ^ θ)` for each set comes to `2 ^ ((θ + o(1)) N)` in all.** -/
theorem grows_pow_k {g : ℕ → ℕ} {θ : ℝ} (c : ℝ) (nonneg : 0 ≤ θ)
    (le : ∀ N, (g N : ℝ) ≤ c * ((cutParameters σ C N).B : ℝ) ^ θ) :
    Grows (fun N => g N ^ (cutParameters σ C N).k) θ := by
  have := grows_two_pow
  have bound : Grows (fun N => 2 ^ N * 2 ^ 2 * (cutParameters σ C N).B ^ 3) 1 := .infer
  have whole : Grows (fun N => (cutParameters σ C N).B ^ (cutParameters σ C N).k) 1 := bound.of_le fun N => by
    rw [show (cutParameters σ C N).B = 2 ^ setSize C N from rfl, ← pow_mul', ← pow_mul', ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := (covers σ C N).2; omega)
  -- Since `B` grows, any larger exponent absorbs the constant.
  refine ⟨nonneg, fun a lt => ?_⟩
  obtain ⟨θ', more, less⟩ := exists_between lt
  obtain ⟨B₀, large⟩ : ∃ B₀ : ℕ, ∀ B ≥ B₀, c * (B : ℝ) ^ θ ≤ (B : ℝ) ^ θ' := by growth
  refine (grows_of_le_rpow whole (nonneg.trans_lt more) ?_).le a (by linarith)
  filter_upwards [eventually_ge_atTop B₀] with N ge
  exact pow_le_pow_rpow ((le N).trans (large _ (ge.trans ((le_max_left ..).trans (le_B σ C N))))) _

theorem small_b : Small fun N => (cutParameters σ C N).b :=
  .of_le (fun N => (cutParameters σ C N).B) fun N => (Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans (a_mul_b σ C N).le

theorem grows_secrets : Grows (fun N => (cutParameters σ C N).b ^ (cutParameters σ C N).k) σ :=
  grows_pow_k σ C 1 (by exact_mod_cast range.nonneg) fun N => (b_near σ C N).1.trans (one_mul _).ge

theorem grows_pieces : Grows (fun N => (cutParameters σ C N).a ^ ((cutParameters σ C N).k / 3)) ((1 - σ) / 3) := by
  have whole := grows_pow_k σ C 2 (sub_nonneg.2 (by exact_mod_cast range.le_one)) (a_le σ C)
  refine (grows_of_le_rpow (w := ((3 : ℕ) : ℝ)⁻¹) whole (by positivity) (.of_forall fun N => ?_)).mono
  conv_rhs => rw [← Nat.div_mul_cancel (Parameters.Valid.thirds (P := cutParameters σ C N)), pow_mul, Nat.cast_pow]
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) three_ne_zero]

theorem grows_retries (c : ℕ) : Grows (fun N => (c * logScale N) ^ (cutParameters σ C N).k) (1 / C) := by
  refine grows_pow_k σ C (c * 2) (by positivity) fun N => ?_
  have : ((N + 1 : ℕ) : ℝ) ≤ 2 * ((max N 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * max N 2)
  rw [mul_assoc, Nat.cast_mul, logScale_eq]
  exact mul_le_mul_of_nonneg_left (by linarith only [this, le_root_B σ C N]) c.cast_nonneg

/-- The exponents of Section 5. -/
theorem sizes : Parameters.Exponents (cutParameters σ C) 0 ((1 - σ) / 3) σ (1 / C) (2 / C) (1 / 4) where
  vertices := (small_b σ C).grows
  pieces := grows_pieces σ C
  secrets := grows_secrets σ C
  retries := grows_retries σ C
  carries := ⟨div_pos two_pos (Nat.cast_pos.2 range.pos), choose_le_rpow σ C⟩
  copies := .of_forall fun N => (enough_copies σ C N).trans (scale_rpow ..).ge

/-! ## A program can compute the parameters -/

variable [Model]

instance : Param (setSize C) := inferInstanceAs (Param fun N => C * Nat.clog 2 (max N 2))

instance : Parameters.Tame (cutParameters σ C) :=
  have : Param fun N => (cutParameters σ C N).B := Param.pow (m := fun _ => 2) (k := setSize C) (small_B σ C).grows.poly
  have := param_floor_mul range.nonneg (setSize C)
  have : Param fun N => (cutParameters σ C N).b :=
    Param.pow (m := fun _ => 2) (k := fun N => ⌊σ * setSize C N⌋₊) (small_b σ C).grows.poly
  { param_k := .of_eq _ fun N => (k_eq σ C N).symm
    param_a := inferInstanceAs (Param fun N => (cutParameters σ C N).B / (cutParameters σ C N).b)
    param_copies := inferInstanceAs (Param fun N => 2 * max N 2)
    small_k := ⟨small_length.grows.of_eventually_le (k_le σ C)⟩
    small_copies := inferInstanceAs (Small fun N => 2 * max N 2)
    pieces := (grows_pieces σ C).poly
    secrets := (grows_secrets σ C).poly }

end cutParameters
end MaxCutOneWay
