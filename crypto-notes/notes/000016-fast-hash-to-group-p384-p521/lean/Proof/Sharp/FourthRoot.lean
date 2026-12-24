import Proof.Instances
import Proof.Hasse
import Proof.Decimal
import Proof.Sharp.Collide

/-! # The fourth-root map: distance from uniform, from the number of collisions -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

private theorem sq_sqrt_p : (C.p : ℝ) = √(C.p : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm

private theorem n_le : (C.n : ℝ) ≤ (√(C.p : ℝ) + 1) ^ 2 := by
  have h := abs_le.1 (abs_trace_le C)
  have e := sq_sqrt_p (C := C)
  simp only [trace] at h
  push_cast at h
  linarith [h.1]

namespace ConstsFourth
variable (k : ConstsFourth C)

include k in
private theorem five_le : 5 ≤ √(C.p : ℝ) := by
  have h : 25 ≤ C.p := by
    have h1 := k.p_mod
    by_contra h
    have h2 : C.p = 15 := by omega
    exact absurd (h2 ▸ C.p_prime) (by decide)
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast h)

/-- The factor that Parseval's identity gives for a branch with 3 p + O(sqrt p) collisions. -/
private theorem factor_le (a : ℝ) :
    C.n * ((√(C.p : ℝ) - 1) ^ 2 + 2 * (√(C.p : ℝ) + a) ^ 2) - (C.p - 1) ^ 2
      ≤ 2 * ((√(C.p : ℝ) + 1) * (√(C.p : ℝ) + a)) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (n_le (C := C))
    (show 0 ≤ (√(C.p : ℝ) - 1) ^ 2 + 2 * (√(C.p : ℝ) + a) ^ 2 by positivity)
  have e := sq_sqrt_p (C := C)
  generalize √(C.p : ℝ) = r at *
  rw [e]
  linarith

private theorem collide_true' :
    ∑ Q, (k.bCount true Q : ℝ) ^ 2 ≤ (√(C.p : ℝ) - 1) ^ 2 + 2 * (√(C.p : ℝ) + 26) ^ 2 := by
  linarith [k.collide_true, sq_sqrt_p (C := C)]

private theorem collide_false' :
    ∑ Q, (k.bCount false Q : ℝ) ^ 2 ≤ (√(C.p : ℝ) - 1) ^ 2 + 2 * (√(C.p : ℝ) + 2069) ^ 2 := by
  linarith [k.collide_false, sq_sqrt_p (C := C), Real.sqrt_nonneg (C.p : ℝ)]

private theorem branch_sharp (e : Bool) {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a)
    (hM : ∑ Q, (k.bCount e Q : ℝ) ^ 2 ≤ (√(C.p : ℝ) - 1) ^ 2 + 2 * (√(C.p : ℝ) + a) ^ 2)
    (h : ∀ ψ : AddChar C.Point ℂ, ψ ≠ 1 → ‖∑ P, ((k.aCount e P : ℝ) : ℂ) * ψ P‖ ≤ σ) :
    ∑ P, |∑ Q, (k.aCount e Q : ℝ) * k.bCount e (P - Q) - (∑ Q, (k.aCount e Q : ℝ)) * (C.p - 1) / C.n|
      ≤ σ * (√2 * ((√(C.p : ℝ) + 1) * (√(C.p : ℝ) + a))) := by
  refine (k.branch_le_of_collide e hM h).trans (mul_le_mul_of_nonneg_left ?_ hσ)
  refine (Real.sqrt_le_sqrt (factor_le a)).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]

/-- The distance is at most sqrt 2 / sqrt p + O(1 / p). -/
theorem tv_mapFourth_le_sqrt_two : tv k.mapFourth ≤ √2 / √(C.p : ℝ) + 2200 / C.p := by
  have b1 := k.branch_sharp true (by positivity) (by norm_num) k.collide_true'
    (k.aCount_char_true ((weil C).at _))
  have b2 := k.branch_sharp false (by positivity) (by norm_num) k.collide_false'
    (k.aCount_char_false ((weil C).at _))
  refine (k.tv_mapFourth_le_of_branch b1 b2).trans ?_
  have h5 := k.five_le
  have e := sq_sqrt_p (C := C)
  have s2 : √(2 : ℝ) ≤ 17 / 12 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 := Real.sqrt_nonneg 2
  generalize √(C.p : ℝ) = r at *
  generalize √(2 : ℝ) = u at *
  have h1 : (2 * r + 1 + 3) / 2 * ((r + 1) * (r + 26)) + (2 * r + 1 + 1) / 2 * ((r + 1) * (r + 2069))
      ≤ 2 * r ^ 3 + 3100 * r ^ 2 := by nlinarith
  have h2 : u / r + 2200 / r ^ 2 = (2 * u * r ^ 3 + 4396 * r ^ 2) / (2 * (r ^ 2) ^ 2) + 2 / r ^ 2 := by
    field_simp; ring
  rw [e, h2]
  gcongr ?_ / _ + _
  linarith [mul_le_mul_of_nonneg_left h1 s0, mul_le_mul_of_nonneg_right s2 (sq_nonneg r), sq_nonneg r]

/-- The bound with the bias of the bytes and a further term t, checked on numbers. -/
theorem tv_mapFourth_add_le (t : ℚ) (m a b : ℕ) (hm : 0 < m ∧ m ^ 2 ≤ C.p)
    (h : (141422 / 100000 / m + 2200 / C.p + 2 * ((2 ^ C.bits - C.p) / 2 ^ C.bits) + t : ℚ) ≤ a / b) :
    tv k.mapFourth + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) + t ≤ a / b := by
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm.1
  have h1 : (m : ℝ) ≤ √(C.p : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hm.2)
  have s : √(2 : ℝ) ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : √2 / √(C.p : ℝ) ≤ 141422 / 100000 / m := by gcongr
  have h3 := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h3
  linarith [k.tv_mapFourth_le_sqrt_two]

end ConstsFourth

/-! ## P-384 and P-521 -/

theorem tv_bytesFourth_sharp_384 : tv (fromBytes k384.mapFourth) ≤ 2 ^ (-191.499 : ℝ) := by
  have := k384.tv_mapFourth_add_le 0 (2 ^ 192 - 1) 14145 (10 ^ 4 * 2 ^ 192) (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_zero, add_zero] at this
  exact ((tv_fromBytes_le _).trans this).trans (div_le_rpow (m := 191499) (by norm_num) (by decide +kernel))

theorem tv_bytesFourth_sharp_521 : tv (fromBytes k521.mapFourth) ≤ 2 ^ (-259.999 : ℝ) := by
  have := k521.tv_mapFourth_add_le 0 (141421 * 2 ^ 260 / 10 ^ 5) 10005 (10 ^ 4 * 2 ^ 260) (by decide +kernel)
    (by decide +kernel)
  rw [Rat.cast_zero, add_zero] at this
  exact ((tv_fromBytes_le _).trans this).trans (div_le_rpow (m := 259999) (by norm_num) (by decide +kernel))

end HashToGroup.Proof
