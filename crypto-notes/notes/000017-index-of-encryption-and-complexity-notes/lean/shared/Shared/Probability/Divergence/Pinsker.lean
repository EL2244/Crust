import Shared.Probability.Divergence.KullbackLeibler
import Shared.Probability.Concentration.SubGaussian

/-! # Pinsker's inequality

It is the Donsker–Varadhan inequality applied to Hoeffding's lemma. -/

noncomputable section

open Real Law

variable {α β : Type*} {μ ν : Law α} {c : ℝ}

/-- The transportation lemma: a change of law moves the mean of a sub-Gaussian variable by at most `√(2 v D)`. -/
theorem Law.SubGaussian.sq_ex_sub_le_klDiv {X : α → ℝ} {v : ℝ} (hX : ν.SubGaussian X v) (pos : 0 < v)
    (h : μ.support ⊆ ν.support) : (μ.ex X - ν.ex X) ^ 2 ≤ 2 * v * klDiv μ ν := by
  obtain ⟨l, hl⟩ : ∃ l, μ.ex X - ν.ex X = v * l := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
  have bound := ex_le_klDiv_add h (hX l)
  rw [ex_const_mul, ex_sub, ex_const, hl] at bound
  rw [hl]
  linarith [mul_le_mul_of_nonneg_left bound pos.le]

theorem two_mul_sq_ex_sub_le_klDiv (h : μ.support ⊆ ν.support) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    2 * (μ.ex φ - ν.ex φ) ^ 2 ≤ klDiv μ ν := by
  have := (subGaussian_of_bounded (μ := ν) fun a _ => ⟨h0 a, h1 a⟩).sq_ex_sub_le_klDiv (by norm_num) h
  linarith

theorem sq_ex_sub_le_two_mul_klDiv (h : μ.support ⊆ ν.support) {φ : α → ℝ} (bound : ∀ a, |φ a| ≤ 1) :
    (μ.ex φ - ν.ex φ) ^ 2 ≤ 2 * klDiv μ ν := by
  simpa using (subGaussian_of_abs_le (μ := ν) fun a _ => bound a).sq_ex_sub_le_klDiv (by norm_num) h

theorem two_mul_sq_pr_sub_le_klDiv (h : μ.support ⊆ ν.support) (E : α → Prop) : 2 * (μ.pr E - ν.pr E) ^ 2 ≤ klDiv μ ν :=
  two_mul_sq_ex_sub_le_klDiv h (fun _ => by split_ifs <;> norm_num) fun _ => by split_ifs <;> norm_num

/-- Pinsker's inequality. -/
theorem pinsker (h : μ.support ⊆ ν.support) : 2 * statDist μ ν ^ 2 ≤ klDiv μ ν := by
  rw [statDist_eq_pr_sub_pr]
  exact two_mul_sq_pr_sub_le_klDiv h _

theorem statDist_le_sqrt_klDiv (h : μ.support ⊆ ν.support) : statDist μ ν ≤ √(klDiv μ ν / 2) :=
  le_sqrt_of_sq_le (by linarith [pinsker h])

theorem KLAtMost.close (h : KLAtMost μ ν c) : Close (√(c / 2)) μ ν :=
  statDist_le_iff.1 (le_sqrt_of_sq_le (by linarith [pinsker h.1, h.2]))

/-- Pinsker's inequality on average. -/
theorem ex_statDist_le_sqrt_ex_klDiv (μ : Law α) {f g : α → Law β}
    (h : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    (μ.ex fun a => statDist (f a) (g a)) ≤ √((μ.ex fun a => klDiv (f a) (g a)) / 2) := by
  rw [← ex_div_const]
  exact le_sqrt_of_sq_le ((μ.ex_sq_le _).trans (μ.ex_mono_support fun a ha => by linarith [pinsker (h a ha)]))

theorem klDiv_eq_zero_iff (h : μ.support ⊆ ν.support) : klDiv μ ν = 0 ↔ μ = ν :=
  ⟨fun zero => close_zero_iff.1 (by simpa using KLAtMost.close ⟨h, zero.le⟩), fun e => e ▸ klDiv_self μ⟩
