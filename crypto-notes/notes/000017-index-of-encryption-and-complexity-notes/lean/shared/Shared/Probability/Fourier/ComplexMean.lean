import Shared.Probability.Fourier.Characters
import Shared.Probability.Uniform

/-! # Expectations of complex functions -/

noncomputable section

open Finset ComplexConjugate

namespace Law

variable {α β ι : Type*}

@[simp] theorem re_cex (μ : Law α) (φ : α → ℂ) : (μ.cex φ).re = μ.ex fun a => (φ a).re := rfl
@[simp] theorem im_cex (μ : Law α) (φ : α → ℂ) : (μ.cex φ).im = μ.ex fun a => (φ a).im := rfl
@[simp] theorem cex_pure (a : α) (φ : α → ℂ) : (Law.pure a).cex φ = φ a := rfl
@[simp] theorem cex_bind (μ : Law α) (f : α → Law β) (φ : β → ℂ) : (μ.bind f).cex φ = μ.cex fun a => (f a).cex φ := rfl
@[simp] theorem cex_map (μ : Law α) (f : α → β) (φ : β → ℂ) : (μ.map f).cex φ = μ.cex fun a => φ (f a) := rfl
theorem cex_congr (μ : Law α) {φ ψ : α → ℂ} (h : ∀ a, φ a = ψ a) : μ.cex φ = μ.cex ψ := congrArg _ (funext h)
theorem cex_eq_sum_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) (φ : α → ℂ) :
    μ.cex φ = ∑ a ∈ s, μ.mass a * φ a := by
  apply Complex.ext <;> simp [μ.ex_eq_sum_of_subset h, Complex.re_sum, Complex.im_sum]
theorem cex_eq_sum_support (μ : Law α) (φ : α → ℂ) : μ.cex φ = ∑ a ∈ μ.support, μ.mass a * φ a :=
  μ.cex_eq_sum_of_subset Subset.rfl φ
theorem cex_eq_sum_mass [Fintype α] (μ : Law α) (φ : α → ℂ) : μ.cex φ = ∑ a, μ.mass a * φ a :=
  μ.cex_eq_sum_of_subset (subset_univ _) φ
@[simp] theorem cex_const (μ : Law α) (c : ℂ) : (μ.cex fun _ => c) = c := by apply Complex.ext <;> simp
theorem cex_ofReal (μ : Law α) (φ : α → ℝ) : (μ.cex fun a => (φ a : ℂ)) = (μ.ex φ : ℝ) := by apply Complex.ext <;> simp
theorem cex_add (μ : Law α) (φ ψ : α → ℂ) : (μ.cex fun a => φ a + ψ a) = μ.cex φ + μ.cex ψ := by
  simp only [cex_eq_sum_support, mul_add, sum_add_distrib]
theorem cex_sub (μ : Law α) (φ ψ : α → ℂ) : (μ.cex fun a => φ a - ψ a) = μ.cex φ - μ.cex ψ := by
  simp only [cex_eq_sum_support, mul_sub, sum_sub_distrib]
theorem cex_const_mul (μ : Law α) (c : ℂ) (φ : α → ℂ) : (μ.cex fun a => c * φ a) = c * μ.cex φ := by
  simp only [cex_eq_sum_support, mul_sum, mul_left_comm c]
theorem cex_mul_const (μ : Law α) (φ : α → ℂ) (c : ℂ) : (μ.cex fun a => φ a * c) = μ.cex φ * c := by
  simp only [cex_eq_sum_support, sum_mul, mul_assoc]
theorem cex_sum (μ : Law α) (s : Finset ι) (φ : ι → α → ℂ) : (μ.cex fun a => ∑ i ∈ s, φ i a) = ∑ i ∈ s, μ.cex (φ i) := by
  simp only [cex_eq_sum_support, mul_sum]
  exact sum_comm
theorem cex_comm (μ : Law α) (ν : Law β) (f : α → β → ℂ) :
    (μ.cex fun a => ν.cex fun b => f a b) = ν.cex fun b => μ.cex fun a => f a b :=
  Complex.ext (μ.ex_comm ν fun a b => (f a b).re) (μ.ex_comm ν fun a b => (f a b).im)
theorem conj_cex (μ : Law α) (φ : α → ℂ) : conj (μ.cex φ) = μ.cex fun a => conj (φ a) := by
  apply Complex.ext <;> simp [ex_neg]
theorem norm_cex_le (μ : Law α) (φ : α → ℂ) : ‖μ.cex φ‖ ≤ μ.ex fun a => ‖φ a‖ := by
  rw [cex_eq_sum_support, ex_eq_sum_support]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.mass_nonneg a)])
theorem norm_cex_sq_le (μ : Law α) (φ : α → ℂ) : ‖μ.cex φ‖ ^ 2 ≤ μ.ex fun a => ‖φ a‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (μ.norm_cex_le φ) 2).trans (μ.ex_sq_le _)
theorem cex_pi_prod [Fintype ι] {A : ι → Type*} (μ : ∀ i, Law (A i)) (φ : ∀ i, A i → ℂ) :
    ((pi μ).cex fun x => ∏ i, φ i (x i)) = ∏ i, (μ i).cex (φ i) := by
  classical
  rw [cex_eq_sum_of_subset _ (s := Fintype.piFinset fun i => (μ i).support)
    fun x hx => Fintype.mem_piFinset.2 (mem_support_pi.1 hx)]
  simp only [cex_eq_sum_support, prod_univ_sum, mass_pi, prod_mul_distrib, Complex.ofReal_prod]

end Law

theorem cex_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (φ : Ω → ℂ) : (unif Ω).cex φ = (∑ ω, φ ω) / Fintype.card Ω := by
  simp only [Law.cex_eq_sum_mass, mass_unif, ← mul_sum]
  push_cast
  ring
