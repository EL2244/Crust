import Shared.Probability.Concentration.Jensen
import ShamirLeakage.Background.Fourier

/-!
# Polynomial phases are nearly orthogonal

The paper quotes Weil's bound, `d / √p`, for the mean of a nonconstant phase of degree at most `d`. Weyl's differencing
gives only `(d / p) ^ (1 / 2 ^ d)`, but it takes a few lines, and it is enough: the theorems assume that `log p` exceeds
`C 2 ^ O(d)` in any case.
-/

namespace ShamirLeakage

open Finset Polynomial ComplexConjugate

section Difference

variable {F : Type*} [Field F] {P : F[X]} {j : ℕ}

/-- The top coefficient of the difference `P(X + y) - P(X)`. -/
theorem coeff_taylor_sub (h : P.natDegree ≤ j + 1) (y : F) :
    (taylor y P - P).coeff j = (j + 1) * P.coeff (j + 1) * y := by
  have linear : (hasseDeriv j P).natDegree < 2 := (natDegree_hasseDeriv_le P j).trans_lt (by omega)
  rw [coeff_sub, taylor_coeff, eval_eq_sum_range' linear]
  simp [sum_range_succ, hasseDeriv_coeff, add_comm 1 j]

theorem natDegree_taylor_sub (h : P.natDegree ≤ j + 1) (y : F) : (taylor y P - P).natDegree ≤ j :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_taylor_sub (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]

end Difference

variable {p : ℕ} [Fact p.Prime]

theorem natCast_succ_ne_zero {j : ℕ} (hj : j + 1 < p) : (j + 1 : ZMod p) ≠ 0 := by
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff (j + 1) p).1 (Nat.not_dvd_of_pos_of_lt j.succ_pos hj)

/-- **Weyl's inequality** in a prime field. -/
theorem weyl (j : ℕ) (hj : j + 1 < p) (P : (ZMod p)[X]) (deg : P.natDegree ≤ j + 1) (top : P.coeff (j + 1) ≠ 0) :
    ‖𝔼 x ∼ unif (ZMod p), e (P.eval x)‖ ^ 2 ^ j ≤ j / p := by
  induction j generalizing P with
  | zero =>
    have (x : ZMod p) : P.eval x = P.coeff 0 + x * P.coeff 1 := by
      simp [eval_eq_sum_range' (Nat.lt_succ_of_le deg), sum_range_succ, mul_comm]
    simp [cex_unif, this, map_add_eq_mul, ← Finset.mul_sum, sum_e_mul, top]
  | succ j ih =>
    set bias := fun y : ZMod p => ‖𝔼 x ∼ unif (ZMod p), e ((taylor y P - P).eval x)‖
    have square : ‖𝔼 x ∼ unif (ZMod p), e (P.eval x)‖ ^ 2 ≤ (unif (ZMod p)).ex bias := by
      have := sq_norm_mean (unif (ZMod p)) fun x => e (P.eval x)
      rw [mean_congr fun x _ => (mean_add_left x fun y => e (P.eval y) * conj (e (P.eval x))).symm, cex_comm] at this
      refine le_trans (le_of_eq ?_) (norm_cex_le _ _)
      simpa [taylor_eval, ← map_neg_eq_conj, sub_eq_add_neg, map_add_eq_mul] using congrArg norm this
    have unit : (j + 1 + 1 : ZMod p) ≠ 0 := by simpa using natCast_succ_ne_zero hj
    calc _ = (‖𝔼 x ∼ unif (ZMod p), e (P.eval x)‖ ^ 2) ^ 2 ^ j := by rw [← pow_mul, ← pow_succ']
      _ ≤ (unif (ZMod p)).ex fun y => bias y ^ 2 ^ j :=
        (pow_le_pow_left₀ (by positivity) square _).trans (Law.jensen_pow _ (fun _ _ => norm_nonneg _) _)
      _ ≤ j / p + (unif (ZMod p)).pr (· = 0) :=
        Law.ex_le_add_pr _ (by positivity)
          (fun y => pow_le_one₀ (norm_nonneg _) (norm_mean_le_const fun _ => norm_e_le _)) fun y hy =>
            ih (by omega) _ (natDegree_taylor_sub deg y) (by rw [coeff_taylor_sub deg]; simp [unit, top, hy])
      _ = _ := by simp [pr_unif_eq, add_div]

/-- Every nonconstant phase of degree at most `d` has mean at most `ε`. -/
def Equidistributed (p : ℕ) [Fact p.Prime] (d : ℕ) (ε : ℝ) : Prop :=
  ∀ P : (ZMod p)[X], 1 ≤ P.natDegree → P.natDegree ≤ d → ‖𝔼 x ∼ unif (ZMod p), e (P.eval x)‖ ≤ ε

variable {d : ℕ} {ε ε' : ℝ}

/-- What stands in for **Theorem 9.2**. -/
theorem equidistributed {B : ℕ} (hB : 0 < B) (large : d * B ^ 2 ^ d < p) : Equidistributed p d (B : ℝ)⁻¹ := by
  intro P pos le
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' pos
  have hd : d < p := (Nat.le_mul_of_pos_right d (by positivity)).trans_lt large
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have top : P.coeff (j + 1) ≠ 0 := hj ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at pos)
  refine le_of_pow_le_pow_left₀ (n := 2 ^ d) (by positivity) (by positivity) ?_
  calc _ ≤ ‖𝔼 x ∼ unif (ZMod p), e (P.eval x)‖ ^ 2 ^ j := pow_le_pow_of_le_one (norm_nonneg _)
        (norm_mean_le_const fun _ => norm_e_le _) (Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ j / p := weyl j (by omega) P hj.le top
    _ ≤ _ := by
      rw [inv_pow, ← one_div, div_le_div_iff₀ hp (by positivity), one_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (by omega)).trans large.le

theorem Equidistributed.mono (h : Equidistributed p d ε) (le : ε ≤ ε') : Equidistributed p d ε' :=
  fun P pos deg => (h P pos deg).trans le

variable {P Q : (ZMod p)[X]}

theorem IsPhase.zero : IsPhase d (0 : (ZMod p)[X]) := by simp [IsPhase]

theorem IsPhase.add (hP : IsPhase d P) (hQ : IsPhase d Q) : IsPhase d (P + Q) :=
  ⟨(natDegree_add_le P Q).trans (max_le hP.1 hQ.1), by simp [hP.2, hQ.2]⟩

theorem IsPhase.sub (hP : IsPhase d P) (hQ : IsPhase d Q) : IsPhase d (P - Q) :=
  ⟨(natDegree_sub_le P Q).trans (max_le hP.1 hQ.1), by simp [hP.2, hQ.2]⟩

theorem IsPhase.monomial {j : ℕ} (pos : 1 ≤ j) (le : j ≤ d) (c : ZMod p) : IsPhase d (monomial j c) :=
  ⟨(natDegree_monomial_le c).trans le, by rw [coeff_monomial, ite_eq_right (by omega)]⟩

theorem IsPhase.succ (hP : IsPhase d P) : IsPhase (d + 1) P := ⟨hP.1.trans d.le_succ, hP.2⟩

theorem IsPhase.eq_zero (hP : IsPhase d P) (h : P.natDegree = 0) : P = 0 := by
  rw [eq_C_of_natDegree_eq_zero h, hP.2, map_zero]

/-- Distinct phases are nearly orthogonal. -/
theorem Equidistributed.corr_le (h : Equidistributed p d ε) (hP : IsPhase d P) (hQ : IsPhase d Q) (ne : P ≠ Q) :
    ‖corr (fun x => e (P.eval x)) Q‖ ≤ ε := by
  have := h (P - Q) (Nat.pos_of_ne_zero fun zero => ne (sub_eq_zero.1 ((hP.sub hQ).eq_zero zero))) (hP.sub hQ).1
  simpa [corr_eq_mean, sub_eq_add_neg, map_add_eq_mul] using this

@[simp] theorem corr_self (P : (ZMod p)[X]) : corr (fun x => e (P.eval x)) P = 1 := by simp [corr_eq_mean, e_mul_e_neg]

end ShamirLeakage
