import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Cube
import ShamirLeakage.Background.Spectrum

/-!
# Splitting a function in two at random (Section 14.1, Step 2)

Give a random sign to each phase on the list of `ψ`, and let `g` be the signed sum of the projections of `ψ` onto those
phases. Then `(ψ + g) / 2` and `(ψ - g) / 2` each correlate only with their own half of the list. A sum with random
signs is rarely large, so `g` can be truncated at a height `L` that is only logarithmic in the length of the list.
-/

noncomputable section

namespace ShamirLeakage.Expansion

open Finset Polynomial

/-- Hoeffding's inequality, for complex numbers with random signs. -/
theorem pr_norm_signed_sum_le {ι : Type} [Fintype ι] {a : ι → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 ≤ 2) {L : ℝ} (hL : 0 ≤ L) :
    (unif (ι → Bool)).pr (fun ω => L < ‖∑ i, bitSign (ω i) * a i‖) ≤ 4 * Real.exp (-(L ^ 2 / 16)) := by
  have both (part : ℂ → ℝ) (le : ∀ x, |part x| ≤ ‖x‖) :
      (unif (ι → Bool)).pr (fun ω => L / 2 ≤ |∑ i, bitSign (ω i) * part (a i)|) ≤ 2 * Real.exp (-(L ^ 2 / 16)) := by
    rw [unif_pi, show L ^ 2 / 16 = (L / 2) ^ 2 / (2 * 2) by ring]
    exact Law.hoeffding_centered_abs (fun _ => unif Bool) univ (fun i b => bitSign b * part (a i))
      (fun i _ => by simp [ex_unif_bool]) (fun i _ b => by simpa [abs_mul] using le (a i)) ha (by positivity)
  refine ((Law.pr_le_add _ fun ω large => ?_).trans
    (add_le_add (both _ Complex.abs_re_le_norm) (both _ Complex.abs_im_le_norm))).trans_eq (by ring)
  have := Complex.norm_le_abs_re_add_abs_im (∑ i, bitSign (ω i) * a i)
  simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at this
  by_contra! small
  linarith [small.1, small.2]

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {η L ε : ℝ} {ψ : ZMod p → ℂ}

/-- Two parts, bounded by `L`, that add up to `ψ` and correlate only with phases on its list. -/
structure IsSplit (d : ℕ) (η L : ℝ) (ψ : ZMod p → ℂ) (part : Bool → ZMod p → ℂ) : Prop where
  add : ∀ x, part true x + part false x = ψ x
  bounded : ∀ b x, ‖part b x‖ ≤ L
  listed : ∀ b, largeSpectrum d η (part b) ⊆ largeSpectrum d (η / 2) ψ

/-- The paper's `g`. -/
def signedSum (ψ : ZMod p → ℂ) {S : Finset (ZMod p)[X]} (ω : S → Bool) (x : ZMod p) : ℂ :=
  ∑ P : S, bitSign (ω P) * (corr ψ P * e (P.val.eval x))

/-- The part of `g` that truncation at height `L` cuts off. -/
def excess (L : ℝ) (g : ℂ) : ℂ := if L < ‖g‖ then g else 0

/-- The paper's `ψ⁺` and `ψ⁻`. -/
def signedPart (L : ℝ) (ψ : ZMod p → ℂ) {S : Finset (ZMod p)[X]} (ω : S → Bool) (b : Bool) (x : ZMod p) : ℂ :=
  2⁻¹ * (ψ x + bitSign b * (signedSum ψ ω x - excess L (signedSum ψ ω x)))

/-- **Implication (14.3).** If the truncation changes little, a part correlates only with phases of its own sign. -/
theorem sign_of_correlates (weyl : Equidistributed p d ε) (hε : 0 ≤ ε) (hη : 0 < η) (hψ : ∀ x, ‖ψ x‖ ≤ 1)
    (card : #(largeSpectrum d (η / 2) ψ) * ε ≤ η / 2) {ω : largeSpectrum d (η / 2) ψ → Bool}
    (good : (unif (ZMod p)).ex (fun x => ‖excess L (signedSum ψ ω x)‖) ≤ η / 2) {b : Bool} {Q : (ZMod p)[X]}
    (hQ : Q ∈ largeSpectrum d η (signedPart L ψ ω b)) : ∃ mem, ω ⟨Q, mem⟩ = b := by
  classical
  obtain ⟨phase, large⟩ := mem_largeSpectrum.1 hQ
  by_contra! other
  set main : ℂ := ∑ P, bitSign (ω P) * (corr ψ P * if P.val = Q then 1 else 0) with hmain
  have cancels : ‖corr ψ Q + bitSign b * main‖ ≤ η / 2 := by
    by_cases mem : Q ∈ largeSpectrum d (η / 2) ψ
    · rw [hmain, sum_eq_single_of_mem ⟨Q, mem⟩ (mem_univ _) fun P _ ne => by simp [Subtype.ext_iff.not.1 ne],
        Bool.eq_not_of_ne (other mem)]
      cases b <;> simpa using (half_pos hη).le
    · rw [hmain, sum_eq_zero fun P _ => by simp [ne_of_mem_of_not_mem P.2 mem], mul_zero, add_zero]
      exact le_of_not_ge fun le => mem (mem_largeSpectrum.2 ⟨phase, le⟩)
  have others : ‖corr (signedSum ψ ω) Q - main‖ ≤ η / 2 := by
    have : corr (signedSum ψ ω) Q = ∑ P, bitSign (ω P) * (corr ψ P * corr (fun x => e (P.val.eval x)) Q) := by
      simp only [corr_eq_mean _ Q, signedSum, Finset.sum_mul, cex_sum, mul_assoc, cex_const_mul]
    rw [this, hmain, ← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ => ε) fun P _ => ?_).trans (by simpa using card)
    simp only [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_bitSign, one_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_corr_le hψ _)).trans ?_
    split_ifs with same
    · simpa [same]
    · simpa using weyl.corr_le (mem_largeSpectrum.1 P.2).1 phase same
  have cut : ‖corr (fun x => excess L (signedSum ψ ω x)) Q‖ ≤ η / 2 := by
    rw [corr_eq_mean]
    exact (norm_cex_le _ _).trans (by simpa using good)
  have split : corr (signedPart L ψ ω b) Q = 2⁻¹ * (corr ψ Q + bitSign b * main +
      bitSign b * (corr (signedSum ψ ω) Q - main - corr (fun x => excess L (signedSum ψ ω x)) Q)) := by
    simp only [corr_eq_mean, signedPart, mul_assoc, add_mul, sub_mul, cex_const_mul, cex_add, cex_sub]
    ring
  have rest : ‖bitSign b * (corr (signedSum ψ ω) Q - main - corr (fun x => excess L (signedSum ψ ω x)) Q)‖ ≤ η := by
    simpa using (norm_sub_le _ _).trans (add_le_add others cut)
  rw [split, norm_mul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by simp] at large
  linarith [(norm_add_le _ _).trans (add_le_add cancels rest)]

/-- **Step 2.** There is a random split that, almost half of the time, keeps any two phases out of the same part. -/
theorem exists_random_split (weyl : Equidistributed p d (η ^ 3 / 16)) (hη : 0 < η) (le_one : η ≤ 1) (hL : 1 ≤ L)
    (tail : 6400 * Real.exp (-(L ^ 2 / 16)) ≤ η ^ 3) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ μ : Law (Bool → ZMod p → ℂ), (∀ part ∈ μ.support, IsSplit d η L ψ part) ∧ ∀ P Q, P ≠ Q →
      μ.pr (fun part => ∃ b, P ∈ largeSpectrum d η (part b) ∧ Q ∈ largeSpectrum d η (part b)) ≤ 0.51 := by
  classical
  obtain ⟨energy, card⟩ := (weyl.mono (by nlinarith [pow_pos hη 2])).largeSpectrum_le (half_pos hη) hψ
  have card : #(largeSpectrum d (η / 2) ψ) * η ^ 3 ≤ 8 * η := by
    linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 card) hη.le]
  set signs := unif (largeSpectrum d (η / 2) ψ → Bool)
  set loss := fun ω : largeSpectrum d (η / 2) ψ → Bool => (unif (ZMod p)).ex fun x => ‖excess L (signedSum ψ ω x)‖
  -- The truncation changes little on average, so for almost all signs. We condition on that.
  have mean : signs.ex loss ≤ η / 200 := by
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun x => (Law.ex_mono _
      (ψ := fun ω => if L < ‖signedSum ψ ω x‖ then (#(largeSpectrum d (η / 2) ψ) : ℝ) else 0) fun ω => ?_).trans ?_
    · unfold excess
      split_ifs
      · exact (norm_sum_le_of_le _ (n := fun _ => 1) fun P _ => by simpa using norm_corr_le hψ _).trans (by simp)
      · exact norm_zero.le
    have rare : signs.pr (fun ω => L < ‖signedSum ψ ω x‖) ≤ η ^ 3 / 1600 := by
      refine (pr_norm_signed_sum_le ?_ (by linarith)).trans (by linarith)
      simpa only [norm_mul, AddChar.norm_apply, mul_one, sum_coe_sort _ fun P => ‖corr ψ P‖ ^ 2]
    rw [Law.ex_ite]
    linarith [mul_le_mul_of_nonneg_right rare (#(largeSpectrum d (η / 2) ψ)).cast_nonneg]
  have likely : 0.99 ≤ signs.pr (loss · ≤ η / 2) := by
    have markov := signs.pr_gt_le (φ := loss) (fun _ => Law.ex_nonneg _ _ fun _ => norm_nonneg _) (half_pos hη)
    simp only [← not_le, Law.pr_not] at markov
    nlinarith [(le_div_iff₀ (half_pos hη)).1 markov]
  have pos : 0 < signs.pr (loss · ≤ η / 2) := by linarith
  have own {ω} (good : loss ω ≤ η / 2) {b Q} (hQ : Q ∈ largeSpectrum d η (signedPart L ψ ω b)) :=
    sign_of_correlates weyl (by positivity) hη hψ (by linarith) good hQ
  refine ⟨(signs.cond (loss · ≤ η / 2)).map (signedPart L ψ), fun part mem => ?_, fun P Q ne => ?_⟩
  · obtain ⟨ω, good, rfl⟩ := Law.mem_support_map.1 mem
    refine ⟨fun x => by simp [signedPart]; ring, fun b x => ?_,
      fun b Q hQ => (own ((Law.mem_support_cond pos).1 good).2 hQ).1⟩
    have cut : ‖bitSign b * (signedSum ψ ω x - excess L (signedSum ψ ω x))‖ ≤ L := by
      unfold excess
      split_ifs <;> simp <;> linarith
    rw [signedPart, norm_mul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by simp]
    linarith [(norm_add_le _ _).trans (add_le_add (hψ x) cut)]
  -- Two phases that correlate with the same part have the same sign.
  rw [Law.pr_map, Law.pr_cond pos, div_le_iff₀ pos]
  refine le_trans (b := 1 / 2) ?_ (by linarith)
  by_cases both : P ∈ largeSpectrum d (η / 2) ψ ∧ Q ∈ largeSpectrum d (η / 2) ψ
  · exact (Law.pr_mono _ fun ω ⟨good, b, hP, hQ⟩ => (own good hP).2.trans (own good hQ).2.symm).trans_eq <|
      (pr_same_value (i := ⟨P, both.1⟩) (j := ⟨Q, both.2⟩) (by simpa)).trans (by simp)
  · exact (Law.pr_eq_zero _ fun ω ⟨good, b, hP, hQ⟩ => both ⟨(own good hP).1, (own good hQ).1⟩).trans_le (by norm_num)

end ShamirLeakage.Expansion
