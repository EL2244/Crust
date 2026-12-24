import GowersFour.Definitions
import GowersFour.Background.PrimeField
import Shared.Probability.Fourier.Abelian
/-! # The Gowers norms and the Cauchy–Schwarz inequality -/

noncomputable section

open BigOperators Finset ComplexConjugate

namespace GowersFour

variable {G α β : Type} [AddCommGroup G]

/-! ## Bounded functions -/

theorem OneBounded.mul {f g : α → ℂ} (hf : OneBounded f) (hg : OneBounded g) : OneBounded fun x => f x * g x :=
  fun x => (norm_mul _ _).trans_le (mul_le_one₀ (hf x) (norm_nonneg _) (hg x))

theorem OneBounded.conj {f : α → ℂ} (hf : OneBounded f) : OneBounded fun x => conj (f x) :=
  fun x => (Complex.norm_conj _).trans_le (hf x)

theorem OneBounded.comp {f : α → ℂ} (hf : OneBounded f) (g : β → α) : OneBounded fun x => f (g x) := fun _ => hf _

theorem OneBounded.deriv {f : G → ℂ} (hf : OneBounded f) (h : G) : OneBounded (Δ h f) := (hf.comp _).mul hf.conj

theorem oneBounded_phase {p : ℕ} [NeZero p] (P : α → ZMod p) : OneBounded fun x => ω (P x) :=
  fun _ => (AddChar.norm_apply _ _).le

theorem OneBounded.norm_mean_le [Fintype α] [Nonempty α] {f : α → ℂ} (hf : OneBounded f) : ‖𝔼 a, f a‖ ≤ 1 :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun a _ => hf a)

/-! ## Derivatives -/

theorem fwdDiff_comp [AddCommGroup α] [AddCommGroup β] (h : G) (φ : α →+ β) (P : G → α) :
    ∂ h (fun x => φ (P x)) = fun x => φ (∂ h P x) := funext fun _ => (map_sub φ _ _).symm

theorem Δ_comm (a b : G) (f : G → ℂ) : Δ a (Δ b f) = Δ b (Δ a f) := funext fun x => by
  simp only [Δ, map_mul, Complex.conj_conj, add_right_comm x a b]
  ring

theorem Δ_mul (h : G) (f g : G → ℂ) : Δ h (fun x => f x * g x) = fun x => Δ h f x * Δ h g x := funext fun x => by
  simp only [Δ, map_mul]
  ring

theorem Δ_mul_conj (h : G) (f g : G → ℂ) : Δ h (fun x => f x * conj (g x)) = fun x => Δ h f x * conj (Δ h g x) :=
  (Δ_mul h f _).trans (funext fun x => by simp only [Δ, map_mul])

/-- The derivative of a phase is the phase of the derivative. -/
theorem Δ_phase {p : ℕ} [NeZero p] (h : G) (P : G → ZMod p) : Δ h (fun x => ω (P x)) = fun x => ω (∂ h P x) :=
  funext fun _ => (AddChar.map_sub_eq_mul_conj _ _ _).symm

/-! ## Cauchy–Schwarz -/

variable [Fintype α] [Fintype β] [Nonempty β]

theorem norm_mean_pow_le (f : β → ℂ) (k : ℕ) : ‖𝔼 a, f a‖ ^ k ≤ 𝔼 a, ‖f a‖ ^ k := by
  grw [RCLike.norm_expect_le (K := ℂ), mean_pow_le fun _ => norm_nonneg _]

theorem norm_mean_sq (f : α → ℂ) : (‖𝔼 a, f a‖ ^ 2 : ℝ) = 𝔼 a, 𝔼 a', f a' * conj (f a) := by
  simp only [← expect_mul, ← mul_expect, ← map_expect (starRingEnd ℂ), Complex.mul_conj, Complex.sq_norm]

/-- A bounded factor is removed by duplicating the variable that it does not involve. -/
theorem cauchy_schwarz {u : β → ℂ} (hu : OneBounded u) (F : β → α → ℂ) :
    ‖𝔼 y, 𝔼 a, u y * F y a‖ ^ 2 ≤ ‖𝔼 a, 𝔼 a', 𝔼 y, F y a' * conj (F y a)‖ := by
  simp only [expect_comm (univ : Finset α) (univ : Finset β), ← norm_mean_sq, ← Complex.ofReal_expect]
  rw [Complex.norm_of_nonneg (by positivity)]
  refine (norm_mean_pow_le _ 2).trans ?_
  gcongr with y
  rw [← mul_expect, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu y)

variable [Fintype G]

/-- In a group, duplicating a variable is differentiating in it. -/
theorem van_der_corput {u : β → ℂ} (hu : OneBounded u) (F : β → G → ℂ) (k : ℕ) :
    ‖𝔼 a, 𝔼 y, u y * F y a‖ ^ (2 * k) ≤ 𝔼 h, ‖𝔼 a, 𝔼 y, Δ h (F y) a‖ ^ k := by
  rw [pow_mul, expect_comm]
  refine le_trans (pow_le_pow_left₀ (sq_nonneg _) ((cauchy_schwarz hu F).trans_eq ?_) k) (norm_mean_pow_le _ k)
  exact congrArg _ ((expect_congr rfl fun a _ => (mean_add_left a _).symm).trans (expect_comm _ _ _))

/-! ## The norms -/

theorem correlation_nonneg (f g : G → ℂ) : 0 ≤ correlation f g := norm_nonneg _

theorem correlation_le_one {f g : G → ℂ} (hf : OneBounded f) (hg : OneBounded g) : correlation f g ≤ 1 :=
  (hf.mul hg.conj).norm_mean_le

theorem correlation_add {p : ℕ} [NeZero p] (f : G → ℂ) (P Q : G → ZMod p) :
    (correlation f fun x => ω (P x + Q x)) = correlation (fun x => f x * conj (ω (P x))) fun x => ω (Q x) := by
  simp only [correlation, AddChar.map_add_eq_mul, map_mul, mul_assoc]

theorem gowersNorm_nonneg (k : ℕ) (f : G → ℂ) : 0 ≤ gowersNorm k f := Real.rpow_nonneg (norm_nonneg _) _

theorem gowersNorm_pow (k : ℕ) (f : G → ℂ) : gowersNorm k f ^ 2 ^ k = ‖meanDerivative k f‖ := by
  rw [gowersNorm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  simp

theorem meanDerivative_one (f : G → ℂ) : meanDerivative 1 f = (‖𝔼 x, f x‖ ^ 2 : ℝ) := by
  rw [norm_mean_sq]
  exact (expect_comm _ _ fun h x => Δ h f x).trans (expect_congr rfl fun x _ => mean_add_left x fun y => f y * conj (f x))

/-- The definition as the paper writes it: the `2 ^ k`th power of the norm is the mean of the `k`th derivatives. -/
theorem meanDerivative_eq (k : ℕ) (f : G → ℂ) : meanDerivative (k + 1) f = (gowersNorm (k + 1) f ^ 2 ^ (k + 1) : ℝ) := by
  induction k generalizing f with
  | zero => rw [gowersNorm_pow, meanDerivative_one, Complex.norm_of_nonneg (sq_nonneg _)]
  | succ k ih =>
    rw [gowersNorm_pow, meanDerivative, expect_congr rfl fun h _ => ih (Δ h f), ← Complex.ofReal_expect,
      Complex.norm_of_nonneg (expect_nonneg fun _ _ => pow_nonneg (gowersNorm_nonneg _ _) _)]

theorem gowersNorm_one (f : G → ℂ) : gowersNorm 1 f ^ 2 = ‖𝔼 x, f x‖ ^ 2 :=
  Complex.ofReal_injective ((meanDerivative_eq 0 f).symm.trans (meanDerivative_one f))

/-- Each norm is an average of the previous norm of the derivatives. -/
theorem gowersNorm_succ (k : ℕ) (f : G → ℂ) :
    gowersNorm (k + 2) f ^ 2 ^ (k + 2) = 𝔼 h, gowersNorm (k + 1) (Δ h f) ^ 2 ^ (k + 1) := by
  refine Complex.ofReal_injective ?_
  rw [← meanDerivative_eq, Complex.ofReal_expect]
  exact expect_congr rfl fun h _ => meanDerivative_eq k _

/-- The norms increase with `k`, starting from the mean. -/
theorem norm_mean_le_gowersNorm (k : ℕ) (f : G → ℂ) : ‖𝔼 x, f x‖ ≤ gowersNorm k f := by
  have step (k : ℕ) (f : G → ℂ) : ‖meanDerivative k f‖ ^ 2 ≤ ‖meanDerivative (k + 1) f‖ := by
    induction k generalizing f with
    | zero => rw [meanDerivative_one, Complex.norm_of_nonneg (sq_nonneg _), meanDerivative]
    | succ k ih =>
      rw [← gowersNorm_pow (k + 2), gowersNorm_succ]
      exact (norm_mean_pow_le _ 2).trans (expect_le_expect fun h _ => (ih _).trans (gowersNorm_pow _ _).ge)
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) (gowersNorm_nonneg k f) ?_
  rw [gowersNorm_pow]
  induction k with
  | zero => rw [pow_zero, pow_one, meanDerivative]
  | succ k ih => rw [pow_succ, pow_mul]; exact (pow_le_pow_left₀ (by positivity) ih 2).trans (step k f)

theorem gowersNorm_le_one {f : G → ℂ} (hf : OneBounded f) (k : ℕ) : gowersNorm k f ≤ 1 := by
  refine Real.rpow_le_one (norm_nonneg _) ?_ (by positivity)
  induction k generalizing f with
  | zero => exact hf.norm_mean_le
  | succ k ih => exact OneBounded.norm_mean_le fun h => ih (hf.deriv h)

theorem gowersNorm_pow_le {f : G → ℂ} (hf : OneBounded f) (k : ℕ) : gowersNorm k f ^ 2 ^ k ≤ gowersNorm k f :=
  pow_le_of_le_one (gowersNorm_nonneg k f) (gowersNorm_le_one hf k) (pow_ne_zero k two_ne_zero)

/-! ## The mean of a linear or quadratic phase -/

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

/-- A linear phase has mean zero unless it is constant. -/
theorem mean_linear_phase {P : G → ZMod p} {ℓ : LinearForm p G} (slope : ∀ a x, ∂ a P x = ℓ a) (h : ℓ ≠ 0) :
    𝔼 x, ω (P x) = 0 := by
  refine by_contra fun ne => h (LinearMap.ext fun a => ZMod.stdAddChar_eq_one_iff.1 (mul_right_cancel₀ ne ?_))
  rw [one_mul, mul_expect, ← mean_add_right a fun x => ω (P x)]
  exact expect_congr rfl fun x _ => by rw [← AddChar.map_add_eq_mul, ← slope a x, fwdDiff, sub_add_cancel]

theorem mean_linear_phases {P : G → G → ZMod p} {B : BilinearForm p G} (slope : ∀ h a x, ∂ a (P h) x = B h a) :
    𝔼 h, ‖𝔼 x, ω (P h x)‖ ≤ (p : ℝ) ^ (-rank B) := by
  classical
  rw [← pr_apply_eq_zero, pr_eq_expect]
  gcongr with h
  split_ifs with zero
  exacts [(oneBounded_phase _).norm_mean_le, by rw [mean_linear_phase (slope h) zero, norm_zero]]

/-- A quadratic phase with a large mean has small rank. -/
theorem mean_quadratic_phase {Q : G → ZMod p} {B : BilinearForm p G} (hessian : ∀ a b x, ∂ b (∂ a Q) x = B a b) :
    ‖𝔼 x, ω (Q x)‖ ^ 2 ≤ (p : ℝ) ^ (-rank B) := by
  rw [← Complex.norm_of_nonneg (sq_nonneg _), ← meanDerivative_one]
  simp only [meanDerivative, Δ_phase]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (mean_linear_phases hessian)

end GowersFour
