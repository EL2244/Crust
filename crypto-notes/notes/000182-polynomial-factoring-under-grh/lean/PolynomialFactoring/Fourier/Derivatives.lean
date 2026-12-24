import PolynomialFactoring.Fourier.Phases

/-!
# Large Fourier coefficients of derivatives

The parts of the inverse theorem (Proposition 14.5) that have nothing to do with colorings. If the derivative of `f`
along `t` correlates with a functional `ξ t` for many `t`, then `ξ` respects many additive quadruples. If `ξ` is a
bilinear form, it is nearly symmetric. If it is symmetric, `f` correlates with a phase that has this polar form.
-/

noncomputable section

namespace PolynomialFactoring

open BigOperators Classical ComplexConjugate Finset

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Fintype V] {f : V → ℂ}

/-- The squared correlation of the derivative of `f` along `t` with the functional `ω`. -/
def weight (f : V → ℂ) (t : V) (ω : V → ZMod ℓ) : ℝ := ‖𝔼 x, Δ t f x * conj (ψ (ω x))‖ ^ 2

/-- The points `t` and `t + g` lie in `T`, and `ξ` grows by `γ` from one to the other. -/
def Grows (T : Finset V) (ξ : V → V →+ ZMod ℓ) (g : V) (γ : V →+ ZMod ℓ) (t : V) : Prop :=
  t ∈ T ∧ t + g ∈ T ∧ ξ (t + g) - ξ t = γ

theorem weight_eq (f : V → ℂ) (t : V) (ω : V →+ ZMod ℓ) :
    (weight f t ω : ℂ) = 𝔼 s, 𝔼 x, Δ s (Δ t f) x * ψ (-ω s) := by
  rw [weight, norm_mean_sq]
  refine expect_congr rfl fun s _ => expect_congr rfl fun x _ => ?_
  simp only [Δ_mul, ← AddChar.map_neg_eq_conj]
  exact congrArg _ (congrFun (Δ_char s ((ψ).compAddMonoidHom (-ω))) x)

private theorem pow_four_le {r : ℝ} {F : V → ℂ} (h : (r : ℂ) = 𝔼 s, F s) : r ^ 4 ≤ 𝔼 s, ‖F s‖ ^ 4 := by
  simpa only [← pow_mul] using (pow_le_pow_left₀ (sq_nonneg r) (sq_le_of_eq_mean h) 2).trans (sq_mean_le _)

/-- Step 1, after Gowers: the graph of `ξ` has many additive quadruples. -/
theorem many_quadruples (hf : ∀ x, ‖f x‖ ≤ 1) (T : Finset V) (ξ : V → V →+ ZMod ℓ) :
    (𝔼 t, if t ∈ T then weight f t (ξ t) else 0) ^ 4 * Fintype.card V ^ 3 ≤
      #{p : V × V × V | ∃ γ, Grows T ξ p.1 γ p.2.1 ∧ Grows T ξ p.1 γ p.2.2} := by
  let g (s t : V) : ℂ := if t ∈ T then ψ (-ξ t s) else 0
  have expand : ((𝔼 t, if t ∈ T then weight f t (ξ t) else 0 : ℝ) : ℂ) =
      𝔼 s, 𝔼 y, 𝔼 x, conj (Δ s f y) * (Δ s f x * g s (x - y)) := by
    have (t : V) : ((if t ∈ T then weight f t (ξ t) else 0 : ℝ) : ℂ) = 𝔼 s, 𝔼 y, Δ s (Δ t f) y * g s t := by
      by_cases h : t ∈ T <;> simp [g, h, weight_eq]
    simp only [Complex.ofReal_expect, this]
    refine (expect_comm ..).trans (expect_congr rfl fun s _ => (expect_comm ..).trans (expect_congr rfl fun y _ => ?_))
    refine Eq.trans (expect_congr rfl fun t _ => ?_) (mean_shift y _)
    simp only [Δ, add_sub_cancel_right, map_mul, Complex.conj_conj]
    rw [add_comm t y, add_right_comm y s]
    ring
  have bound (s : V) : ‖𝔼 y, 𝔼 x, conj (Δ s f y) * (Δ s f x * g s (x - y))‖ ^ 4 ≤ U2 (g s) := by
    refine (box_inequality (norm_Δ_le hf s) (fun y => (Complex.norm_conj _).trans_le (norm_Δ_le hf s y)) _).trans_eq ?_
    have (d x : V) : 𝔼 y, Δ d (fun x => g s (x - y)) x = 𝔼 t, Δ d (g s) t :=
      Eq.trans (by simp only [Δ, add_sub_right_comm]) (mean_reflect x _)
    simp only [this, Fintype.expect_const, U2]
  have count : ((𝔼 s, U2 (g s) : ℝ) : ℂ) =
      𝔼 d, 𝔼 t, 𝔼 t', if ∃ γ, Grows T ξ d γ t ∧ Grows T ξ d γ t' then 1 else 0 := by
    have square (h : V → ℂ) : ((‖𝔼 t, h t‖ ^ 2 : ℝ) : ℂ) = 𝔼 t, 𝔼 t', h t * conj (h t') := by
      simp only [Complex.ofReal_pow, ← Complex.mul_conj', conj_mean, ← mul_expect, ← expect_mul]
    simp only [U2, Complex.ofReal_expect, square]
    refine (expect_comm ..).trans (expect_congr rfl fun d _ => (expect_comm ..).trans (expect_congr rfl fun t _ =>
      (expect_comm ..).trans (expect_congr rfl fun t' _ => ?_)))
    by_cases h : t ∈ T ∧ t + d ∈ T ∧ t' ∈ T ∧ t' + d ∈ T
    · refine Eq.trans (expect_congr rfl fun s _ => ?_) ((mean_functional (ξ (t' + d) - ξ t' - (ξ (t + d) - ξ t))).trans
        (if_congr (by simp [Grows, h, sub_eq_zero]) rfl rfl))
      simp only [Δ, g, h, ite_true, ← AddChar.map_sub_eq_mul_conj, AddMonoidHom.sub_apply]
      congr 1
      ring
    · rw [ite_eq_right fun ⟨_, k, k'⟩ => h ⟨k.1, k.2.1, k'.1, k'.2.1⟩]
      simp only [not_and_or] at h
      rcases h with h | h | h | h <;> simp [Δ, g, h]
  refine (mul_le_mul_of_nonneg_right ((pow_four_le expand).trans (expect_le_expect fun s _ => bound s))
    (by positivity)).trans_eq (Complex.ofReal_injective ?_)
  have : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Complex.ofReal_mul, count, Complex.ofReal_natCast, ← sum_boole]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, Fintype.sum_prod_type, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  field_simp

/-- Step 2, after Green and Tao: the form is symmetric on a large subgroup. -/
theorem nearly_symmetric (hf : ∀ x, ‖f x‖ ≤ 1) (β : V →+ V →+ ZMod ℓ) :
    (𝔼 t, weight f t (β t)) ^ 4 * (β.flip - β).ker.index ≤ 1 := by
  let u (z x : V) : ℂ := f (z - x) * f x * ψ (β (z - x) x)
  have bounded (z x : V) : ‖u z x‖ ≤ 1 := by simpa [u] using mul_le_one₀ (hf (z - x)) (norm_nonneg _) (hf x)
  have expand : ((𝔼 t, weight f t (β t) : ℝ) : ℂ) = 𝔼 z, 𝔼 y, 𝔼 x, u z y * (conj (u z x) * ψ ((β.flip - β) x y)) := by
    have square (h : V → ℂ) : ((‖𝔼 x, h x‖ ^ 2 : ℝ) : ℂ) = 𝔼 y, 𝔼 x, h x * conj (h y) := by
      simp only [Complex.ofReal_pow, ← Complex.mul_conj', conj_mean, ← mul_expect, ← expect_mul]
    simp only [weight, Complex.ofReal_expect, square]
    refine (expect_comm ..).trans (Eq.trans (expect_congr rfl fun y _ => ?_) (expect_comm ..))
    refine (expect_comm ..).trans (Eq.trans (expect_congr rfl fun x _ => ?_) (expect_comm ..))
    refine Eq.trans (expect_congr rfl fun t _ => ?_) (mean_shift (x + y) _)
    have phases : conj (ψ (β t x)) * ψ (β t y) =
        ψ (β (x + t) y) * conj (ψ (β (y + t) x)) * ψ ((β.flip - β) x y) := by
      simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, map_add, AddMonoidHom.add_apply,
        AddMonoidHom.sub_apply, AddMonoidHom.flip_apply]
      congr 1
      ring
    simp only [u, Δ, map_mul, Complex.conj_conj, show t + (x + y) - y = x + t by abel,
      show t + (x + y) - x = y + t by abel]
    linear_combination f (x + t) * conj (f x) * conj (f (y + t)) * f y * phases
  refine le_trans (mul_le_mul_of_nonneg_right ((pow_four_le expand).trans (expect_le univ_nonempty fun z _ => ?_))
    (Nat.cast_nonneg _)) (mean_form (β.flip - β)).le
  refine (box_inequality (fun x => (Complex.norm_conj _).trans_le (bounded z x)) (bounded z) _).trans_eq ?_
  generalize β.flip - β = γ
  simp only [Δ, ← AddChar.map_sub_eq_mul_conj, map_add, AddMonoidHom.add_apply, add_sub_cancel_left,
    Fintype.expect_const]

/-- Step 3: a symmetric form can be integrated. -/
theorem exists_correlating_phase [Module (ZMod ℓ) V] (hf : ∀ x, ‖f x‖ ≤ 1) (β : V →+ V →+ ZMod ℓ)
    (symmetric : ∀ x y, β x y = β y x) : ∃ χ, IsPhase χ β ∧ 𝔼 t, weight f t (β t) ≤ ‖𝔼 x, f x * conj (χ x)‖ ^ 2 := by
  obtain ⟨χ, phase⟩ := exists_phase β symmetric
  obtain ⟨ξ, large⟩ := exists_char (f := fun x => f x * conj (χ x)) fun x => by
    rw [norm_mul, Complex.norm_conj, phase.norm, mul_one]; exact hf x
  obtain ⟨ω, hω⟩ := exists_functional ℓ ξ
  refine ⟨_, add_zero β ▸ phase.mul (.functional ω),
    le_of_eq_of_le (expect_congr rfl fun t _ => ?_) (large.trans_eq ?_)⟩
  · simp only [weight, Δ_mul, phase.conjugate.derivative, mul_left_comm _ (conj (χ t)), ← mul_expect, norm_mul,
      Complex.norm_conj, phase.norm, one_mul, AddMonoidHom.neg_apply, AddChar.map_neg_eq_conj]
  · simp only [hω, map_mul, mul_assoc]

end PolynomialFactoring
