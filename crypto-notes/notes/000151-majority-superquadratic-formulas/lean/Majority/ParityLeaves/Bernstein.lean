import Shared.Probability.Fourier.Abelian

/-!
# A mixture of slow waves cannot jump

A form of Bernstein's inequality. If a bounded sequence has almost no correlation with the waves that change when the
argument goes up by two, then the sequence itself changes little when the argument goes up by two.

The paper filters out the slow waves with a Schwartz function. We work in a finite cyclic group. There the inequality is
easy for a sequence that is bounded in the Euclidean norm, and we reduce to that case by multiplying the sequence by a
window that is concentrated near 0 and is itself a mixture of slow waves.
-/

namespace Majority.ParityLeaves
open Finset
open scoped ZMod

variable {N : ℕ} [NeZero N]

/-- The wave j ↦ exp(2πi j / N). -/
local notation "e" => (ZMod.stdAddChar (N := N))

theorem norm_wave_neg_sub_one (a : ZMod N) : ‖e (-a) - 1‖ = ‖e a - 1‖ := by
  rw [← Complex.norm_conj (e a - 1), AddChar.map_neg_eq_conj, map_sub, map_one]

/-- Parseval's identity. The Fourier transform `𝓕 g k` is the correlation of `g` with the wave of frequency `k`. -/
theorem parseval (g : ZMod N → ℂ) : ∑ k, ‖𝓕 g k‖ ^ 2 = N * ∑ j, ‖g j‖ ^ 2 := by
  have h := (ZMod.isPrimitive_stdAddChar N).sum_comp_mulShift fun ψ => ‖∑ j, g j * ψ j‖ ^ 2
  rw [AddChar.parseval_sum, ZMod.card, ← Equiv.sum_comp (.neg _)] at h
  simpa [ZMod.dft_apply, mul_comm] using h

/-- The inequality for a sequence of Euclidean norm at most `E`. -/
theorem bernstein_euclidean {g : ZMod N → ℂ} {d : ZMod N} {α δ E : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (bounded : ∑ j, ‖g j‖ ^ 2 ≤ E ^ 2) (slow : ∀ k, α ≤ ‖e (k * d) - 1‖ → ‖𝓕 g k‖ ≤ δ) :
    ‖g d - g 0‖ ≤ α * E + 2 * δ := by
  have each (k : ZMod N) : ‖𝓕 g k * (e (k * d) - 1)‖ ≤ α * ‖𝓕 g k‖ + 2 * δ := by
    have two : ‖e (k * d) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [AddChar.norm_apply]; norm_num)
    rw [norm_mul]
    rcases le_total α ‖e (k * d) - 1‖ with h | h
    · linarith [mul_le_mul (slow k h) two (norm_nonneg _) hδ, mul_nonneg hα (norm_nonneg (𝓕 g k))]
    · linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (𝓕 g k))]
  have cauchy : ∑ k, ‖𝓕 g k‖ ≤ N * E := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => ‖𝓕 g k‖)
    rw [parseval, card_univ, ZMod.card] at h
    exact le_of_sq_le_sq (by linarith [mul_le_mul_of_nonneg_left bounded (sq_nonneg (N : ℝ))]) (by positivity)
  have inversion (y : ZMod N) : ∑ k, 𝓕 g k * e (k * y) = N * g y := by
    simpa [ZMod.dft_apply (𝓕 g), mul_comm] using congrFun (ZMod.dft_dft g) (-y)
  have expand : ∑ k, 𝓕 g k * (e (k * d) - 1) = N * (g d - g 0) := by
    rw [mul_sub, ← inversion, ← inversion]; simp [mul_sub]
  have h := norm_sum_le_of_le univ fun k _ => each k
  rw [expand, norm_mul, Complex.norm_natCast, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left (a := (N : ℝ)) (by linarith [mul_le_mul_of_nonneg_left cauchy hα])
    (Nat.cast_pos.2 (Nat.pos_of_neZero N))

/-- A constant fraction of all waves are slow. -/
theorem exists_slow_waves {K : ℕ} (hN : N = 1000 ^ 2 * K) :
    ∃ B : Finset (ZMod N), #B = K ∧ ∀ b ∈ B, ‖e (b * 2) - 1‖ ≤ 1 / 25000 := by
  refine ⟨(range K).image Nat.cast, (card_image_of_injOn fun a ha b hb h => ?_).trans (card_range K), fun _ member => ?_⟩
  · have ha := mem_range.1 ha; have hb := mem_range.1 hb
    rw [← ZMod.val_cast_of_lt (show a < N by omega), h, ZMod.val_cast_of_lt (by omega)]
  obtain ⟨b, hb, rfl⟩ := mem_image.1 member
  have wave : e (b * 2) = Complex.exp (Complex.I * (4 * Real.pi * b / N : ℝ)) := by
    have h := ZMod.stdAddChar_coe (N := N) (b * 2)
    push_cast at h ⊢
    exact h.trans (congrArg _ (by ring))
  have small : (1000 ^ 2 * b : ℝ) ≤ N := by have := mem_range.1 hb; exact_mod_cast (by omega : 1000 ^ 2 * b ≤ N)
  rw [wave]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_neZero N))]
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four b.cast_nonneg, b.cast_nonneg (α := ℝ)]

/-- **Bernstein's inequality,** for a sequence that is bounded by `ν`. -/
theorem bernstein (hN : 1000 ^ 2 ∣ N) {g : ZMod N → ℂ} {ν δ : ℝ} (hδ : 0 ≤ δ) (bounded : ∀ j, ‖g j‖ ≤ ν)
    (slow : ∀ k, 1 / 25000 ≤ ‖e (k * 2) - 1‖ → ‖𝓕 g k‖ ≤ δ) : ‖g 2 - g 0‖ ≤ ν / 12 + 2 * δ := by
  obtain ⟨K, hN⟩ := hN
  obtain ⟨B, card, hB⟩ := exists_slow_waves hN
  have hK : 0 < K := by have := Nat.pos_of_neZero N; omega
  have hν := (norm_nonneg _).trans (bounded 0)
  have mean {X : ZMod N → ℂ} {M : ℝ} (h : ∀ b ∈ B, ‖X b‖ ≤ M) : ‖(∑ b ∈ B, X b) / K‖ ≤ M := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity)]
    exact (norm_sum_le_of_le B h).trans (by simp [card])
  -- The window is the mean of the slow waves.
  let w (j : ZMod N) : ℂ := (∑ b ∈ B, e (-(b * j))) / K
  have w_zero : w 0 = 1 := by simp [w, card, hK.ne']
  have w_two : ‖w 2 - 1‖ ≤ 1 / 25000 := by
    simpa [w, sub_div, card, hK.ne'] using mean fun b hb => (norm_wave_neg_sub_one _).trans_le (hB b hb)
  have w_norm : ∑ j, ‖w j‖ ^ 2 = 1000 ^ 2 := by
    have eq : w = 𝓕 fun b => if b ∈ B then (K : ℂ)⁻¹ else 0 := by
      funext j; simp [w, ZMod.dft_apply, div_eq_mul_inv, sum_mul]
    rw [eq, parseval]
    simp only [apply_ite fun z : ℂ => ‖z‖ ^ 2, norm_zero, zero_pow two_ne_zero, sum_ite_mem, univ_inter, sum_const, card,
      norm_inv, Complex.norm_natCast, nsmul_eq_mul, congrArg (Nat.cast (R := ℝ)) hN]
    push_cast; field_simp; norm_num
  have windowed := bernstein_euclidean (g := fun j => g j * w j) (d := 2) (α := 2 / 25000) (E := ν * 1000) (by norm_num) hδ
    (by positivity) (by
      rw [mul_pow, ← w_norm, mul_sum]
      exact sum_le_sum fun j _ => by rw [norm_mul, mul_pow]; gcongr; exact bounded j) fun k hk => by
    have shift : 𝓕 (fun j => g j * w j) k = (∑ b ∈ B, 𝓕 g (k + b)) / K := by
      simp only [ZMod.dft_apply, smul_eq_mul, w, sum_div, mul_sum, mul_add, neg_add, AddChar.map_add_eq_mul]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by rw [mul_comm j b]; ring
    refine shift ▸ mean fun b hb => slow _ ?_
    have triangle := norm_sub_le (e ((k + b) * 2) - 1) (e (k * 2) * (e (b * 2) - 1))
    rw [norm_mul, AddChar.norm_apply, show e ((k + b) * 2) - 1 - e (k * 2) * (e (b * 2) - 1) = e (k * 2) - 1 by
      rw [add_mul, AddChar.map_add_eq_mul]; ring] at triangle
    linarith [hB b hb]
  have triangle := norm_sub_le (g 2 * w 2 - g 0 * w 0) (g 2 * (w 2 - 1))
  rw [norm_mul, show g 2 * w 2 - g 0 * w 0 - g 2 * (w 2 - 1) = g 2 - g 0 by rw [w_zero]; ring] at triangle
  linarith [mul_le_mul (bounded 2) w_two (norm_nonneg _) hν]

end Majority.ParityLeaves
