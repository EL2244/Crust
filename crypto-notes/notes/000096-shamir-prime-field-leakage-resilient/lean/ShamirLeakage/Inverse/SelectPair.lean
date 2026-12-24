import ShamirLeakage.Inverse.Cover

/-!
# One pair carries the average over the directions (Section 16.6, Step 1)

In almost every direction, the relations that come from the few pairs are inequivalent and include all the large ones.
So the expansion for fewer parties writes the average of the derivatives as a sum with one term for each pair.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z : (ZMod p)[X]} {d k C : ℕ} {ψ : ZMod p → ZMod p → ℂ}

namespace Setting

variable (setting : Setting I Z d k) {𝓕 : Finset (Pair I Z d k (k / 200))}

/-- In the direction `h`, two of the pairs in `𝓕` give equivalent relations. -/
def Collides (𝓕 : Finset (Pair I Z d k (k / 200))) (h : (ZMod p)[X]) : Prop :=
  ∃ P ∈ 𝓕, ∃ P' ∈ 𝓕, P ≠ P' ∧ (setting.relation P h).Equivalent (setting.relation P' h)

theorem pr_collides_le (large : 2 ^ (8 * (C + d + 2)) ≤ k) (card : #𝓕 ≤ few k)
    (distinct : ∀ P ∈ 𝓕, ∀ P' ∈ 𝓕, P.Equivalent P' → P = P') :
    (directions Z k).pr (setting.Collides 𝓕) ≤ 2⁻¹ ^ (C * k) := by
  have hk := setting.large
  have hp := inv_le_half_pow (large.trans setting.lt_prime.le)
  have pairs : (#𝓕 : ℝ) * #𝓕 ≤ 2 ^ k := by
    linarith [few_sq_add_lt (k := k) (by omega), pow_le_pow_left₀ (#𝓕).cast_nonneg card 2]
  calc _ ≤ #𝓕 * (#𝓕 * (2 ^ #I * (p : ℝ)⁻¹ ^ (k / 4))) := by
        refine Law.pr_exists_mem_le_card_mul _ 𝓕 fun P hP => Law.pr_exists_mem_le_card_mul _ 𝓕 fun P' hP' => ?_
        by_cases same : P = P'
        · exact (Law.pr_eq_zero _ fun _ h => h.1 same).trans_le (by positivity)
        · exact (Law.pr_mono _ fun _ => And.right).trans
            (setting.pr_relation_equivalent_le (mt (distinct P hP P' hP') same))
    _ ≤ 2 ^ (k + #I) * (2⁻¹ ^ (8 * (C + d + 2))) ^ (k / 4) := by
        rw [← mul_assoc, ← mul_assoc, pow_add]
        gcongr
    _ ≤ _ := by
        rw [← pow_mul]
        have : k ≤ 8 * (k / 4) := by omega
        exact two_pow_mul_half_pow_le (by linarith [setting.card_le_mul, Nat.mul_le_mul_left (C + d + 2) this])

/-- In a typical direction, the expansion has one term for each pair. -/
theorem expand_derivatives (expansion : ExpansionHolds d C k) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) (card : #𝓕 ≤ few k)
    {h : (ZMod p)[X]} (explained : ¬setting.Unexplained 𝓕 (C + 1) ψ h) (apart : ¬setting.Collides 𝓕 h) :
    ‖productMean I k (derivatives ψ h) - ∑ P ∈ 𝓕, (setting.relation P h).term (derivatives ψ h)‖ ≤ 2⁻¹ ^ (C * k) := by
  classical
  have power (n : ℕ) : (2 : ℝ) ^ (-(n * k : ℝ)) = 2⁻¹ ^ (n * k) := by rw [half_pow_eq_rpow, Nat.cast_mul]
  have apart (P) (hP : P ∈ 𝓕) (P') (hP' : P' ∈ 𝓕) (same : (setting.relation P h).Equivalent (setting.relation P' h)) :
      P = P' := by_contra fun ne => apart ⟨P, hP, P', hP', ne, same⟩
  have root := few_le_sqrt (k := k) (by have := setting.large; omega)
  have lists : ListsLarge (𝓕.image (setting.relation · h)) C (derivatives ψ h) := by
    refine ⟨?_, fun ρ large => by_contra fun new =>
      explained ⟨ρ, ?_, fun P hP same => new ⟨_, mem_image_of_mem _ hP, same⟩⟩⟩
    · simp only [forall_mem_image]
      exact fun P hP P' hP' same => by rw [apart P hP P' hP' same]
    · rwa [← power, Nat.cast_succ]
  have := expansion p I setting.toIsConfiguration _ (norm_derivatives_le hψ h) _
    ((Nat.cast_le.2 card_image_le).trans (card.trans root)) lists
  rwa [power, sum_image fun P hP P' hP' same => apart P hP P' hP' (by simpa only [same] using .refl _)] at this

end Setting

/-- **Inequality (16.16).** If the derivatives have a large average, so does the term of one pair. -/
theorem exists_large_pair : ForLargeK fun d C k => ExpansionHolds d (2 * C + 2 : ℕ) k →
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)) (Z : (ZMod p)[X]) (setting : Setting I Z d k)
      (ψ : ZMod p → ZMod p → ℂ), (∀ z x, ‖ψ z x‖ ≤ 1) →
      2⁻¹ ^ (2 * C * k) ≤ ‖𝔼 h ∼ directions Z k, productMean I k (derivatives ψ h)‖ →
      ∃ P, 2⁻¹ ^ ((2 * C + 1) * k) ≤ ‖𝔼 h ∼ directions Z k, (setting.relation P h).term (derivatives ψ h)‖ := by
  for_large_k [few_pairs_explain.comp fun _ C => 2 * C + 2 + 1, .le fun d C => 2 ^ (8 * (2 * C + 2 + 1 + d + 2))]
  intro d C k ⟨explain, large⟩ expansion p _ I Z setting ψ hψ average
  classical
  obtain ⟨𝓕, card, distinct, unexplained⟩ := explain p I Z setting ψ hψ
  set Λ := fun h => productMean I k (derivatives ψ h)
  set M := fun P h => (setting.relation P h).term (derivatives ψ h)
  set bad := fun h => setting.Unexplained 𝓕 (2 * C + 2 + 1) ψ h ∨ setting.Collides 𝓕 h
  set δ : ℝ := 2⁻¹ ^ ((2 * C + 1) * k)
  have pos : 0 < δ := by positivity
  have room : (#𝓕 : ℝ) + 3 < 2 ^ k := by linarith [few_add_lt (k := k) (by have := setting.large; omega)]
  -- The expansion holds outside the bad directions, which are rare. So it holds on average.
  have rare : (directions Z k).pr bad * 2 ^ k ≤ 2 * δ := by
    have := (Law.pr_or_le _ _ _).trans (add_le_add unexplained (setting.pr_collides_le large card distinct))
    have step : 2 ^ k * 2⁻¹ ^ ((2 * C + 2 + 1) * k) ≤ δ := two_pow_mul_half_pow_le (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ k)]
  have pointwise (h) : ‖Λ h - ∑ P ∈ 𝓕, M P h‖ ≤ δ + if bad h then 2 ^ k else 0 := by
    split_ifs with typical
    · have : ‖Λ h‖ ≤ 1 := norm_productMean_le_one (norm_derivatives_le hψ h)
      have : ‖∑ P ∈ 𝓕, M P h‖ ≤ #𝓕 := by
        simpa using norm_sum_le_of_le 𝓕 fun P _ => (setting.relation P h).norm_term_le_one (norm_derivatives_le hψ h)
      linarith [norm_sub_le (Λ h) (∑ P ∈ 𝓕, M P h)]
    · rw [add_zero]
      exact (setting.expand_derivatives expansion hψ card (not_or.1 typical).1 (not_or.1 typical).2).trans
        (half_pow_le_iff.2 (by nlinarith))
  have error : ‖(directions Z k).cex Λ - ∑ P ∈ 𝓕, (directions Z k).cex (M P)‖ ≤ 3 * δ := by
    rw [← cex_sum, ← cex_sub]
    refine (norm_cex_le _ _).trans ((Law.ex_mono _ pointwise).trans ?_)
    rw [Law.ex_add, Law.ex_const, Law.ex_ite]
    linarith
  -- There are too few pairs for all their terms to be small.
  by_contra! small
  have terms : ‖∑ P ∈ 𝓕, (directions Z k).cex (M P)‖ ≤ #𝓕 * δ := by
    simpa using norm_sum_le_of_le 𝓕 fun P _ => (small P).le
  have : 2 ^ k * δ ≤ 2⁻¹ ^ (2 * C * k) := two_pow_mul_half_pow_le (by linarith)
  linarith [norm_sub_norm_le ((directions Z k).cex Λ) (∑ P ∈ 𝓕, (directions Z k).cex (M P)),
    mul_lt_mul_of_pos_right room pos]

end ShamirLeakage.Inverse
