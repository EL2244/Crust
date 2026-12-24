import ShamirLeakage.Background.Weyl

/-! # A bounded function correlates with only a short list of phases (Lemma 9.7) -/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {ε η : ℝ} {ψ : ZMod p → ℂ} {P : (ZMod p)[X]}

/-- The phases of degree at most `d` with which `ψ` has correlation at least `η`. -/
def largeSpectrum (d : ℕ) (η : ℝ) (ψ : ZMod p → ℂ) : Finset (ZMod p)[X] :=
  {P ∈ (randomPoly (ZMod p) (d + 1)).support | P.coeff 0 = 0 ∧ η ≤ ‖corr ψ P‖}

theorem mem_largeSpectrum : P ∈ largeSpectrum d η ψ ↔ IsPhase d P ∧ η ≤ ‖corr ψ P‖ := by
  simp [largeSpectrum, IsPhase, mem_degreeLT_succ, and_assoc]

/-- Bessel's inequality for nearly orthogonal phases. -/
theorem Equidistributed.bessel (h : Equidistributed p d ε) (hε : 0 ≤ ε) (hψ : ∀ x, ‖ψ x‖ ≤ 1) {S : Finset (ZMod p)[X]}
    (hS : ∀ P ∈ S, IsPhase d P) : ∑ P ∈ S, ‖corr ψ P‖ ^ 2 ≤ 1 + ε * #S := by
  classical
  set σ := ∑ P ∈ S, ‖corr ψ P‖ ^ 2 with hσ
  set g := fun x => ∑ P ∈ S, conj (corr ψ P) * e (-P.eval x)
  have inner : 𝔼 x ∼ unif (ZMod p), ψ x * g x = σ := by
    simp only [g, hσ, Finset.mul_sum, cex_sum, mul_left_comm (ψ _), cex_const_mul, ← corr_eq_mean]
    push_cast
    exact sum_congr rfl fun P _ => Complex.conj_mul' _
  have expand : (((unif (ZMod p)).ex fun x => ‖g x‖ ^ 2 : ℝ) : ℂ) =
      ∑ P ∈ S, ∑ Q ∈ S, corr ψ P * conj (corr ψ Q) * corr (fun x => e (P.eval x)) Q := by
    simp only [← cex_ofReal, Complex.ofReal_pow, ← Complex.conj_mul', g, map_sum, Finset.sum_mul_sum, cex_sum]
    refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
    rw [corr_eq_mean fun x => e (P.eval x), ← cex_const_mul]
    refine mean_congr fun x _ => ?_
    simp only [map_mul, ← map_neg_eq_conj, neg_neg, Complex.conj_conj]
    ring
  have entry (P) (hP : P ∈ S) (Q) (hQ : Q ∈ S) : ‖corr ψ P * conj (corr ψ Q) * corr (fun x => e (P.eval x)) Q‖ ≤
      (if P = Q then ‖corr ψ P‖ ^ 2 else 0) + ‖corr ψ P‖ * ‖corr ψ Q‖ * ε := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    split_ifs with same
    · rw [same, corr_self, norm_one, mul_one, sq]
      exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_left (h.corr_le (hS P hP) (hS Q hQ) same) (by positivity)
  have : σ ^ 2 ≤ σ + #S * σ * ε :=
    calc σ ^ 2 ≤ (unif (ZMod p)).ex fun x => ‖g x‖ ^ 2 := by simpa [inner] using sq_norm_mean_mul_le (unif _) hψ g
      _ ≤ ∑ P ∈ S, ∑ Q ∈ S, ((if P = Q then ‖corr ψ P‖ ^ 2 else 0) + ‖corr ψ P‖ * ‖corr ψ Q‖ * ε) :=
        (congrArg Complex.re expand).trans_le <| (Complex.re_le_norm _).trans <|
          norm_sum_le_of_le _ fun P hP => norm_sum_le_of_le _ (entry P hP)
      _ = σ + (∑ P ∈ S, ‖corr ψ P‖) ^ 2 * ε := by
        simp only [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← sq]
        exact congrArg (· + _) (sum_congr rfl fun P hP => by simp [hP])
      _ ≤ _ := by gcongr; exact sq_sum_le_card_mul_sum_sq
  have pos : 0 < 1 + ε * #S := by positivity
  nlinarith

/-- **Lemma 9.7.** The list has at most `2 / η ^ 2` members. -/
theorem Equidistributed.largeSpectrum_le (h : Equidistributed p d (η ^ 2 / 2)) (hη : 0 < η) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ∑ P ∈ largeSpectrum d η ψ, ‖corr ψ P‖ ^ 2 ≤ 2 ∧ #(largeSpectrum d η ψ) ≤ 2 / η ^ 2 := by
  have upper := h.bessel (by positivity) hψ (S := largeSpectrum d η ψ) fun P hP => (mem_largeSpectrum.1 hP).1
  have lower : ∑ _P ∈ largeSpectrum d η ψ, η ^ 2 ≤ ∑ P ∈ largeSpectrum d η ψ, ‖corr ψ P‖ ^ 2 :=
    sum_le_sum fun P hP => pow_le_pow_left₀ hη.le (mem_largeSpectrum.1 hP).2 2
  rw [sum_const, nsmul_eq_mul] at lower
  rw [le_div_iff₀ (by positivity)]
  constructor <;> linarith

theorem card_largeSpectrum_le {A : ℕ} (large : d * (2 * 4 ^ A) ^ 2 ^ d < p) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    #(largeSpectrum d (2⁻¹ ^ A) ψ) ≤ 2 * 4 ^ A := by
  have square : ((2⁻¹ : ℝ) ^ A) ^ 2 = (4 ^ A)⁻¹ := by rw [← pow_mul, pow_mul', ← inv_pow]; norm_num
  have := (((equidistributed (by positivity) large).mono (ε' := (2⁻¹ ^ A) ^ 2 / 2)
    (by rw [square]; push_cast; rw [mul_inv_rev, div_eq_mul_inv])).largeSpectrum_le (by positivity) hψ).2
  rw [square, div_inv_eq_mul] at this
  exact_mod_cast this

end ShamirLeakage
