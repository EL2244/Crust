import Vrf.Math.TableGauss.Statement
import Common.Tools.GaussTail
import Common.Tools.GaussConv
import Common.Tools.Given
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # Exact Gaussians: masses, classes, masks, products -/
noncomputable section
namespace Vrf.TableGauss
open Common Common.Gauss Real Finset
open scoped ENNReal

theorem ripple_pos (ν : ℝ) : 0 < ripple ν := exp_pos _

theorem ripple_small {ν : ℝ} (h : 1 ≤ ν) : ripple ν ≤ 1 / 1000 := by
  have p := pi_sq_gt
  have e : (1000 : ℝ) ≤ exp 10 := by
    have : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ exp 1 ^ 10 := by gcongr
      _ = exp 10 := by rw [← exp_nat_mul]; norm_num
  calc ripple ν ≤ exp (-10) := exp_le_exp.2 (by nlinarith)
    _ ≤ 1 / 1000 := by rw [exp_neg, one_div]; gcongr

/-- A power of two that bounds a multiple of the ripple. -/
theorem ripple_le {ν : ℝ} {k : ℕ} (h0 : 0 ≤ ν) (h : 0.6931471808 * k + 0.75 ≤ 19.7392 * ν) : 2.1 * ripple ν ≤ 1 / 2 ^ k := by
  have p := pi_sq_gt
  have l := log_two_lt_d9
  have k0 : (0 : ℝ) ≤ k := by positivity
  have e : (2.1 : ℝ) ≤ exp 0.75 := by
    have := Real.sum_le_exp_of_nonneg (x := 0.75) (by norm_num) 5
    refine le_trans ?_ this
    norm_num [sum_range_succ, Nat.factorial]
  calc 2.1 * ripple ν ≤ exp 0.75 * ripple ν := by have := ripple_pos ν; gcongr
    _ ≤ exp (-(k * log 2)) := by rw [ripple, ← exp_add, exp_le_exp]; nlinarith
    _ = 1 / 2 ^ k := by rw [exp_neg, exp_nat_mul, exp_log two_pos, one_div]

theorem delta_le {a : ℝ} (h : 1 ≤ a) : delta a ≤ 2.01 * ripple (a ^ 2) := by
  have s := ripple_small (ν := a ^ 2) (by nlinarith)
  have p := ripple_pos (a ^ 2)
  refine (delta_le_geom (by linarith)).trans ?_
  change 2 * (ripple (a ^ 2) * (1 - ripple (a ^ 2))⁻¹) ≤ _
  have : (1 - ripple (a ^ 2))⁻¹ ≤ 1.005 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  nlinarith

theorem product : Product := fun _ _ _ p p' => by
  refine (statDist_map _ _ _).trans ((statDist_each _ _ _).trans_eq ?_)
  exact Equiv.sum_comp (Fintype.equivFin _).symm fun i => statDist (p i) (p' i)

theorem masses : Masses := fun σ h => ⟨fun x => (gauss_le h.ne' 0 x).trans (ENNReal.ofReal_le_ofReal (by
    rw [one_div]; exact inv_anti₀ (by positivity) (le_theta_zero h))),
  fun t ht => by rw [← mean_ind]; exact tail_abs h.ne' ht⟩

theorem total : Total := fun ν h => by
  have h0 : 0 < ν := by linarith
  have s1 : 1 ≤ √ν := one_le_sqrt.2 h
  have e : ∀ c : ℝ, ∑' y : ℤ, exp (-(y - c) ^ 2 / (2 * ν)) = theta √ν c := fun c => by simp only [theta, rho, sq_sqrt h0.le]
  have r : √(2 * π * ν) = √ν * √(2 * π) := by rw [sqrt_mul (by positivity), mul_comm]
  refine ⟨fun c => ?_, ?_⟩
  · rw [e, r]
    refine (theta_abs_sub_le (by linarith) c).trans ?_
    have := delta_le s1
    rw [sq_sqrt h0.le] at this
    rw [mul_comm]; gcongr
  · have := e 0
    simp only [sub_zero] at this
    rw [this, r]; exact le_theta_zero (by linarith)

theorem mean_class (p : PMF ℤ) {m : ℤ} (hm : m ≠ 0) (r : ℤ) :
    mean p (fun x => if x ≡ r [ZMOD m] then 1 else 0) = ∑' k : ℤ, p (r + m * k) := by
  have inj : Function.Injective fun k : ℤ => r + m * k := fun a b h => mul_left_cancel₀ hm (add_left_cancel h)
  rw [mean, ← inj.tsum_eq]
  · exact tsum_congr fun k => by rw [if_pos (Int.modEq_iff_dvd.2 ⟨-k, by ring⟩), mul_one]
  · intro x hx
    by_cases h : x ≡ r [ZMOD m]
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
      exact ⟨-k, by simp only; linarith⟩
    · simp [h] at hx

theorem classes : Classes := fun σ m h1 hm => by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have s0 : 0 < σ := by linarith
  have a1 : 1 ≤ σ / m := by rw [le_div_iff₀ (by linarith)]; linarith
  have one : ∀ r : ℤ, mean (gauss σ) (fun x => if x ≡ r [ZMOD m] then 1 else 0) ≤
      .ofReal ((1 + 2.01 * ripple ((σ / m) ^ 2)) / m) := fun r => by
    rw [mean_class _ (by omega), tsum_gauss_class s0.ne' 0 (by omega), Int.cast_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have := delta_le a1
    have := delta_nonneg (σ / m)
    calc _ ≤ σ / m * √(2 * π) * (1 + delta (σ / m)) / (σ * √(2 * π)) := by
          gcongr
          exacts [(theta_mem (by linarith) le_rfl _).2, le_theta_zero s0]
      _ = (1 + delta (σ / m)) / m := by field_simp
      _ ≤ _ := by gcongr
  exact ⟨one, by rw [mean_comm]; exact mean_le _ fun y _ => one y⟩

theorem agree : Agree := fun σ h => by
  refine (classes σ 4 (by norm_num) (by push_cast; linarith)).2.trans (ENNReal.ofReal_le_ofReal ?_)
  have := ripple_le (ν := (σ / (4 : ℕ)) ^ 2) (k := 1000) (by positivity) (by push_cast; nlinarith)
  have p := ripple_pos ((σ / (4 : ℕ)) ^ 2)
  generalize (1 : ℝ) / 2 ^ 1000 = x at this ⊢
  push_cast at *
  linarith

theorem doubled_apply {s : ℝ} (hs : 0 < s) (x : ℤ) :
    (gauss (s / 2)).map (2 * ·) x = if Even x then .ofReal (rho s x / theta (s / 2) 0) else 0 := by
  rw [← mean_ind_eq, mean_map]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [mean_congr _ fun a _ => ind_congr (p' := a = k) (by omega), mean_ind_eq, gauss_apply (by positivity),
      ← rho_mul two_ne_zero]
    congr 3; push_cast; ring
  · exact (mean_ind_eq_zero _ _).2 fun a _ e => h ⟨a, by omega⟩

theorem doubled' {s : ℝ} (hs : 0 < s) : (gauss (s / 2)).map (2 * ·) = given (gauss s) Even := PMF.ext fun x => by
  have t := theta_pos hs 0
  have t2 := theta_pos (half_pos hs) 0
  have e : (gauss s).toOuterMeasure {x | Even x} = .ofReal (theta (s / 2) 0 / theta s 0) := by
    have := tsum_gauss_class hs.ne' 0 (m := 2) two_ne_zero 0
    rw [← mean_class _ two_ne_zero] at this
    rw [← mean_ind]
    refine (mean_congr _ fun a _ => ?_).trans (this.trans (by norm_num))
    by_cases h : Even a
    · rw [ind_pos h, if_pos (Int.modEq_zero_iff_dvd.2 (even_iff_two_dvd.1 h))]
    · rw [ind_neg h, if_neg fun c => h (even_iff_two_dvd.2 (Int.modEq_zero_iff_dvd.1 c))]
  rw [doubled_apply hs, given_apply (by rw [e]; simpa using div_pos t2 t), e]
  by_cases h : Even x
  · rw [if_pos h, if_pos h, gauss_apply hs.ne', ← ENNReal.ofReal_inv_of_pos (div_pos t2 t),
      ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) t).le, sub_zero]
    congr 1; field_simp
  · rw [if_neg h, if_neg h, zero_mul]

theorem sqrt_quarter {ν : ℝ} (h : 0 ≤ ν) : √(ν / 4) = √ν / 2 := by
  rw [sqrt_div h, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]

theorem doubled : Doubled := fun ν h => by rw [sqrt_quarter h.le]; exact doubled' (by positivity)

theorem masked : Mask := fun ν l h => by
  intro p g ε
  set Λ : ℝ := 1 + (l : ℝ) ^ 2 with hΛ
  have Λ1 : 1 ≤ Λ := by nlinarith [sq_nonneg (l : ℝ)]
  have ν1 : 1 ≤ ν := by linarith
  have w1 : 1 ≤ ν / Λ := by rw [le_div_iff₀ (by linarith)]; linarith
  set a := √ν
  set c := √(ν * Λ)
  set w := √(ν / Λ)
  have a1 : 1 ≤ a := one_le_sqrt.2 ν1
  have a2 : a ^ 2 = ν := sq_sqrt (by linarith)
  have ac : a ≤ c := sqrt_le_sqrt (by nlinarith)
  have hw : 1 ≤ w := one_le_sqrt.2 w1
  have wc : w * c = a * a := by
    rw [← sqrt_mul (by linarith), ← sqrt_mul (by linarith)]; congr 1; field_simp
  have app := conv_gauss_apply (a := a) (b := a) (c := c) (w := w) (by linarith) (by linarith) (by linarith) l
    (by rw [sq_sqrt (by positivity), a2]; ring) wc 0 0
  simp only [mul_zero, add_zero, zero_add, sub_zero] at app
  have da := delta_nonneg a
  have dc := delta_nonneg c
  have dw := delta_nonneg w
  have dca : delta c ≤ delta a := delta_antitone (by linarith) ac
  have dw' : delta w ≤ 2.01 * ripple (ν / Λ) := by have := delta_le hw; rwa [sq_sqrt (by linarith)] at this
  have rp := ripple_pos (ν / Λ)
  have rs := ripple_small w1
  have k : theta c 0 / (theta a 0 * theta a 0) = (1 + delta c) / (1 + delta a) ^ 2 / (w * √(2 * π)) := by
    rw [theta_zero_eq (by linarith), theta_zero_eq (by linarith)]
    have : c = a * a / w := by rw [← wc]; field_simp
    generalize delta c = x
    rw [this]; field_simp
  have band : ∀ u, (l = 0 → u = 0) → |theta c 0 / (theta a 0 * theta a 0) * theta w u - 1| ≤ ε := fun u hu => by
    by_cases l0 : l = 0
    · have Λe : Λ = 1 := by rw [hΛ, l0]; simp
      have t := theta_pos (s := a) (by linarith) 0
      rw [hu l0, show c = a by simp only [c, a, Λe, mul_one], show w = a by simp only [w, a, Λe, div_one],
        show theta a 0 / (theta a 0 * theta a 0) * theta a 0 - 1 = 0 by field_simp; ring, abs_zero]
      positivity
    have Λ2 : 2 ≤ Λ := by
      have : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast (by have := sq_pos_of_ne_zero l0; omega : (1 : ℤ) ≤ l ^ 2)
      linarith
    have da' : delta a ≤ 2.01 * (ripple (ν / Λ) / 1000) := by
      refine (delta_le a1).trans ?_
      have h2 : ν / Λ ≤ ν / 2 := by gcongr
      have : ripple ν = ripple (ν / Λ) * ripple (ν - ν / Λ) := by rw [ripple, ripple, ripple, ← exp_add]; congr 1; ring
      rw [a2, this, div_eq_mul_one_div _ 1000]
      gcongr
      exact ripple_small (by linarith)
    obtain ⟨lo, hi⟩ := theta_mem (a := w) (by linarith) le_rfl u
    have W : 0 < w * √(2 * π) := by positivity
    have k1 : (1 + delta c) / (1 + delta a) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have k2 : 1 - 2 * delta a ≤ (1 + delta c) / (1 + delta a) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg da (mul_nonneg da da), mul_nonneg da da]
    rw [k, div_mul_eq_mul_div, mul_div_assoc]
    rw [mul_comm, ← le_div_iff₀ W] at lo
    rw [mul_comm, ← div_le_iff₀ W] at hi
    generalize theta w u / (w * √(2 * π)) = x at *
    generalize (1 + delta c) / (1 + delta a) ^ 2 = y at *
    have x0 : 0 ≤ x := by linarith
    simp only [ε]
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg da dw]
  have rel : ∀ x, |(p x).toReal - (g x).toReal| ≤ ε * (g x).toReal := fun x => by
    have t := mul_pos (div_pos (theta_pos (s := c) (by linarith) 0) (mul_pos (theta_pos (s := a) (by linarith) 0)
      (theta_pos (s := a) (by linarith) 0))) (theta_pos (s := w) (by linarith) (l * a ^ 2 * x / c ^ 2))
    have := band (l * a ^ 2 * x / c ^ 2) fun e => by simp [e]
    simp only [p, mask]
    rw [app, ENNReal.toReal_mul, ENNReal.toReal_ofReal t.le, ← sub_one_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    gcongr
  have ε0 : 0 ≤ ε := by positivity
  refine ⟨rel, RatioLe.statDist_le ε0 fun x => ?_⟩
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_toReal (g.apply_ne_top x),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (rel x)).2])
end Vrf.TableGauss
