import List123.Background.RationalFunctions
import List123.Identity.Flats

/-! # The fractions `f^u / f_C` and their derivatives -/

noncomputable section

open Finset

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Arrangement K σ E] {B C : Finset E} {e x : E} {v : σ → K}

/-- The form `f_e`, as a rational function. -/
def form (e : E) : RatFun σ K := ofPoly (linear (f e))

@[simp] theorem form_ne_zero (e : E) : form e ≠ 0 := mt ofPoly_eq_zero.1 (linear_ne_zero (Arrangement.f_ne_zero e))

/-- The logarithmic derivative `f_e(v) / f_e`. It is the value of the paper's `ω_e` on the vector `v`. -/
def dlog (e : E) (v : σ → K) : RatFun σ K := algebraMap K _ (f e ⬝ᵥ v) / form e

theorem ξ_smul_form (v : σ → K) (e : E) : ξ v • form e = algebraMap K _ (f e ⬝ᵥ v) := ξ_smul_linear v (f e)

theorem ξ_smul_form_zpow (v : σ → K) (e : E) (k : ℤ) : ξ v • form e ^ k = k * dlog e v * form e ^ k := by
  rw [ξ_smul_zpow, ξ_smul_form, zpow_sub_one₀ (form_ne_zero e), dlog]
  ring

variable [Fintype E]

/-- `f^u`, with an integer exponent for each form. -/
def power (u : E → ℤ) : RatFun σ K := ∏ e, form e ^ u e

@[simp] theorem power_zero : power (0 : E → ℤ) = 1 := by simp [power]

theorem power_add (u u' : E → ℤ) : power (u + u') = power u * power u' := by
  simp [power, zpow_add₀, prod_mul_distrib]

theorem ξ_smul_power (v : σ → K) (u : E → ℤ) : ξ v • power u = (∑ e, u e * dlog e v) * power u := by
  classical
  unfold power
  induction (univ : Finset E) using Finset.induction_on with
  | empty => simp
  | insert e s he ih => rw [prod_insert he, sum_insert he, ξ_smul_mul, ξ_smul_form_zpow, ih]; ring

/-- `f^u / f_C`. -/
def frac (u : E → ℤ) (C : Finset E) : RatFun σ K := power u / ∏ e ∈ C, form e

theorem power_mul_frac (u' u : E → ℤ) (C : Finset E) : power u' * frac u C = frac (u + u') C := by
  rw [frac, frac, power_add]; ring

theorem frac_zero_ne_zero (C : Finset E) : frac 0 C ≠ 0 := by simp [frac, prod_eq_zero_iff]

variable [DecidableEq E]

/-- The unit vector `ε_e`. -/
abbrev ε (e : E) : E → ℤ := Pi.single e 1

@[simp] theorem power_ε (e : E) : power (ε e) = form e := by
  rw [power, prod_eq_single e] <;> simp +contextual

theorem frac_add_ε (u : E → ℤ) (e : E) (C : Finset E) : frac (u + ε e) C = form e * frac u C := by
  rw [← power_mul_frac, power_ε]

theorem frac_erase (u : E → ℤ) (hx : x ∈ B) : frac u (B.erase x) = form x * frac u B := by
  rw [frac, frac, ← mul_prod_erase B _ hx, ← mul_div_assoc, mul_div_mul_left _ _ (form_ne_zero x)]

theorem frac_eq_insert (u : E → ℤ) (he : e ∉ C) : frac u C = form e * frac u (insert e C) := by
  rw [← frac_erase u (mem_insert_self e C), erase_insert he]

theorem frac_eq_power (u : E → ℤ) (C : Finset E) : frac u C = power fun e => u e - if e ∈ C then 1 else 0 := by
  have : ∏ e ∈ C, form e = power fun e => if e ∈ C then 1 else 0 := by
    rw [power, ← prod_subset (subset_univ C)] <;> simp +contextual
  rw [frac, div_eq_iff (by simp [prod_eq_zero_iff]), this, ← power_add]
  exact congrArg power (funext fun e => by simp)

theorem dlog_mul_frac (u : E → ℤ) (hv : Vanishes C v) (e : E) :
    dlog e v * frac u C = (f e ⬝ᵥ v) • frac u (insert e C) := by
  by_cases he : e ∈ C
  · simp [dlog, hv e he]
  · rw [frac_eq_insert u he, dlog, ← mul_assoc, div_mul_cancel₀ _ (form_ne_zero e), Algebra.smul_def]

/-- The derivative of a fraction, in a direction along which its denominator is constant. -/
theorem ξ_smul_frac (u : E → ℤ) (hv : Vanishes C v) : ξ v • frac u C = (∑ e, u e * dlog e v) * frac u C := by
  rw [frac_eq_power, ξ_smul_power]
  refine congrArg (· * _) (sum_congr rfl fun e _ => ?_)
  by_cases he : e ∈ C
  · simp [dlog, hv e he]
  · simp [he]

/-- Writing `f_e` in terms of `B` expresses `f_e / f_B` by fractions with one form fewer in the denominator. -/
theorem form_mul_frac (u : E → ℤ) (hB : Independent B) (he : e ∈ flat B) :
    form e * frac u B = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • frac u (B.erase x) := by
  have : form e = ∑ x ∈ B, (f e ⬝ᵥ dual B x) • form x := by
    simpa only [form, map_sum, map_smul] using congrArg (fun a => ofPoly (linear a)) (hB.expand he)
  rw [this, sum_mul]
  exact sum_congr rfl fun x hx => by rw [frac_erase u hx, Algebra.smul_mul_assoc]

/-- The same, divided by `f_e`. -/
theorem partial_fractions (u : E → ℤ) (hB : Independent B) (he : e ∈ flat B) :
    ∑ x ∈ B, dlog e (dual B x) * frac u (B.erase x) = frac u B := by
  refine mul_left_cancel₀ (form_ne_zero e) ?_
  rw [form_mul_frac u hB he, mul_sum]
  exact sum_congr rfl fun x _ => by rw [dlog, ← mul_assoc, mul_div_cancel₀ _ (form_ne_zero e), Algebra.smul_def]

/-- In the coordinates given by `B`, a monomial is differentiated as usual. -/
theorem ξ_dual_smul_power (hB : Independent B) (hx : x ∈ B) {u : E → ℤ} (hu : ∀ e ∉ B, u e = 0) :
    ξ (dual B x) • power u = (u x : K) • power (u - ε x) := by
  have : power u = form x * power (u - ε x) := by rw [← power_ε, ← power_add, add_sub_cancel]
  rw [ξ_smul_power, sum_eq_single_of_mem x (mem_univ x), this]
  · simp [dlog, hB.apply_dual hx hx, Algebra.smul_def, mul_assoc]
  · intro e _ hex
    by_cases he : e ∈ B
    · simp [dlog, hB.apply_dual he hx, hex]
    · simp [hu e he]

end List123
