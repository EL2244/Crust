import Proof.FourthRoot.CharBound
import Proof.Constants
import Proof.Derive.Count
import Proof.Weil.Main

/-! # Hasse's bound, from the bound on character sums and the Moebius identity -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem sum_xchi (c : C.F) :
    ∑ P : C.Point, xchi c P = ∑ x : C.F, quadraticChar C.F ((x - c) * g C x) := by
  have h0 : xchi c (0 : C.Point) = 0 := rfl
  have e (P : C.Point) (h : P ∈ univ.erase 0) : xchi c P = quadraticChar C.F (xOf P - c) := by
    cases P with
    | zero => exact absurd rfl (ne_of_mem_erase h)
    | some x y hn => rfl
  have z : ∑ x : C.F, quadraticChar C.F (x - c) = 0 :=
    (Equiv.sum_comp (Equiv.subRight c) _).trans (quadraticChar_sum_zero ringChar_ne_two)
  rw [← add_sum_erase _ _ (mem_univ 0), h0, zero_add, sum_congr rfl e,
    ← sum_fiberwise (s := univ.erase 0) (g := xOf), ← add_zero (∑ x : C.F, quadraticChar C.F (_ * _)), ← z,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => quadraticChar C.F (x - c)) fun P hP => by rw [(mem_filter.1 hP).2],
    sum_const, show #{P ∈ univ.erase (0 : C.Point) | xOf P = x} = _ from
      (congrArg card (by ext; simp)).trans (card_xOf x), map_mul]
  split_ifs with h
  · rw [(quadraticChar_one_iff_isSquare (g_ne_zero x)).2 h, nsmul_eq_mul]; ring
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 h, nsmul_eq_mul]; ring

namespace Consts
variable (k : Consts C)

theorem chi_eta : quadraticChar C.F k.eta = 1 := (quadraticChar_one_iff_isSquare k.eta_ne_zero).2 k.eta_isSquare

theorem bijective_direct : Function.Bijective fun W => k.x0 + k.eta * W :=
  Finite.injective_iff_bijective.1 fun _ _ h => mul_left_cancel₀ k.eta_ne_zero (add_left_cancel h)

theorem bijective_other : Function.Bijective fun W => k.x1 - k.eta / W :=
  Finite.injective_iff_bijective.1 fun a b h => by
    simpa [div_eq_mul_inv, k.eta_ne_zero] using h

theorem sum_chi_x0 : ∑ x : C.F, quadraticChar C.F ((x - k.x0) * g C x) = trace C - 1 := by
  have e (W : C.F) : quadraticChar C.F ((k.x0 + k.eta * W - k.x0) * g C (k.x0 + k.eta * W))
      = -quadraticChar C.F (g C (k.x1 - k.eta / W)) - if W = 0 then 1 else 0 := by
    split_ifs with h
    · rw [h, div_zero, sub_zero, k.g_x1, ← neg_one_mul (k.eta ^ 3), map_mul, map_mul, map_pow, chi_neg_one,
        k.chi_eta]
      simp
    · rw [show (k.x0 + k.eta * W - k.x0) * g C (k.x0 + k.eta * W)
        = -1 * k.eta * (W ^ 2) ^ 2 * g C (k.x1 - k.eta / W) by linear_combination k.eta * W * k.moebius h]
      simp only [map_mul, chi_neg_one, k.chi_eta, quadraticChar_sq_one' (pow_ne_zero 2 h)]; ring
  rw [← k.bijective_direct.sum_comp]
  simp only [e, sum_sub_distrib, sum_neg_distrib]
  rw [k.bijective_other.sum_comp fun x => quadraticChar C.F (g C x), sum_chi_g]; simp

theorem sum_chi_x1 : ∑ x : C.F, quadraticChar C.F ((x - k.x1) * g C x) = -trace C - 1 := by
  have e (W : C.F) : quadraticChar C.F ((k.x1 - k.eta / W - k.x1) * g C (k.x1 - k.eta / W))
      = quadraticChar C.F (g C (k.x0 + k.eta * W)) - if W = 0 then 1 else 0 := by
    split_ifs with h
    · rw [h, mul_zero, add_zero, k.g_x0, map_pow, k.chi_eta]; simp
    · rw [show (k.x1 - k.eta / W - k.x1) * g C (k.x1 - k.eta / W)
        = k.eta * (W⁻¹ ^ 2) ^ 2 * g C (k.x0 + k.eta * W) by
          rw [← neg_neg (g C (k.x0 + _)), ← k.moebius h]; field_simp; ring]
      simp only [map_mul, k.chi_eta, quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero h))]; ring
  rw [← k.bijective_other.sum_comp]
  simp only [e, sum_sub_distrib]
  rw [k.bijective_direct.sum_comp fun x => quadraticChar C.F (g C x), sum_chi_g]; simp

end Consts

/-- Hasse's bound. -/
theorem abs_trace_le (C : Curve) : |(trace C : ℝ)| ≤ 2 * √(C.p : ℝ) := by
  have h (c : C.F) : |((∑ x : C.F, quadraticChar C.F ((x - c) * g C x) : ℤ) : ℝ)| ≤ 2 * √(C.p : ℝ) + 1 := by
    have := weil C c 1
    simp only [AddChar.one_apply, mul_one] at this
    rwa [← Int.cast_sum, Complex.norm_intCast, sum_xchi] at this
  have h0 := h (Consts.byRule C).x0
  have h1 := h (Consts.byRule C).x1
  rw [Consts.sum_chi_x0, abs_le] at h0
  rw [Consts.sum_chi_x1, abs_le] at h1
  push_cast at h0 h1
  rw [abs_le]; constructor <;> linarith [h0.1, h1.1]

theorem trace_sq_le (C : Curve) : trace C ^ 2 ≤ 4 * C.p := by
  have := sq_le_sq' (abs_le.1 (abs_trace_le C)).1 (abs_le.1 (abs_trace_le C)).2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
  exact_mod_cast this.trans_eq (by norm_num : (2 : ℝ) ^ 2 * C.p = 4 * C.p)

end HashToGroup.Proof
