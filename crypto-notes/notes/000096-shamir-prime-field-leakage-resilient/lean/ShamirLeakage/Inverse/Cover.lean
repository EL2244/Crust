import ShamirLeakage.Inverse.Descent
import ShamirLeakage.Inverse.FewPairs

/-!
# A few pairs give all the large relations of the derivatives (Lemma 16.5)

Large relations in many directions integrate to a pair. The functions themselves correlate with that pair's phases, for
some linear terms, so its entries come from short lists, and there are only a few such pairs.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z Q : (ZMod p)[X]} {d k A E : ℕ} {ψ : ZMod p → ZMod p → ℂ}

/-- The `(R, S)` such that `φ` correlates with the phases of both `R + ξ X` and `R - S + ξ X`, for some `ξ`. -/
def pairList (d : ℕ) (η : ℝ) (φ : ZMod p → ℂ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
  (largeSpectrum d η φ ×ˢ largeSpectrum d η φ).image fun P => (P.1 - monomial 1 (P.1.coeff 1), P.1 - P.2)

/-- If the response is often large, it has a large Fourier coefficient, and the pair's entry is on the list. -/
theorem Pair.mem_pairList {ν : ℕ} (P : Pair I Z d k ν) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) {z : ZMod p} {μ η : ℝ} (hη : 0 < η)
    (often : μ ≤ (unif (ZMod p)).pr fun y => η ≤ ‖P.response ψ z y‖) :
    (P.R z, P.S z) ∈ pairList (d + 1) (μ * η ^ 2) (ψ z) := by
  obtain ⟨ξ, -, largest⟩ := exists_max_image univ (fun ξ => ‖fourier (P.response ψ z) ξ‖) univ_nonempty
  have large : μ * η ^ 2 ≤ ‖fourier (P.response ψ z) ξ‖ :=
    calc μ * η ^ 2 ≤ (unif (ZMod p)).ex fun y => ‖P.response ψ z y‖ ^ 2 :=
          (le_div_iff₀ (by positivity)).1 <|
            (often.trans (Law.pr_mono _ fun y le => pow_le_pow_left₀ hη.le le 2)).trans <|
              Law.pr_ge_le _ (fun _ => by positivity) (by positivity)
      _ ≤ ∑ ζ, ‖fourier (P.response ψ z) ζ‖ * ‖fourier (P.response ψ z) ξ‖ :=
          (parseval _).symm.trans_le <| sum_le_sum fun ζ hζ => by rw [sq]; gcongr; exact largest ζ hζ
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (P.sum_fourier_response_le hψ z)
  have linear : IsPhase (d + 1) (monomial 1 ξ) := .monomial le_rfl d.succ_pos ξ
  refine mem_image.2 ⟨(P.R z + monomial 1 ξ, P.R z - P.S z + monomial 1 ξ), mem_product.2 ⟨?_, ?_⟩, ?_⟩
  · exact mem_largeSpectrum.2 ⟨(P.isPhase_R z).add linear, large.trans (P.fourier_response_le hψ z ξ).1⟩
  · exact mem_largeSpectrum.2
      ⟨((P.isPhase_R z).sub (P.isPhase_S z).succ).add linear, large.trans (P.fourier_response_le hψ z ξ).2⟩
  · simp [P.no_linear_term]

/-- A pair with whose phases the derivatives correlate, in many directions, has almost all its entries on the lists. -/
theorem Setting.isListed (setting : Setting I Z d k) (P : Pair I Z d k (k / 200)) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1)
    (dense : 2⁻¹ ^ (E * k) ≤ (directions Z k).pr fun h =>
      ∀ z ∈ I, P.modulus.eval z ≠ 0 → 2⁻¹ ^ A ≤ ‖corr (derivatives ψ h z) (P.delta z (h.eval z))‖) :
    P.IsListed fun z => pairList (d + 1) (2⁻¹ ^ (1000 * (d + 1) * (E + 1) + A * 2)) (ψ z) := by
  have := mul_spare_le d k
  have roots := (card_filter_eval_eq_zero_le P.modulus_ne_zero I).trans P.modulus_le
  refine card_le_of_imp_or roots (setting.card_thin_le dense) fun z hz unlisted =>
    or_iff_not_imp_left.2 fun root => lt_of_not_ge fun thick => unlisted ?_
  rw [pow_add, pow_mul _ A]
  refine P.mem_pairList hψ (by positivity) (thick.trans (Law.pr_mono _ ?_))
  rintro _ ⟨h, correlates, rfl⟩
  simpa only [P.corr_delta, norm_mul, AddChar.norm_apply, mul_one] using correlates z hz root

/-- In the direction `h`, the derivatives have a term of size `2 ^ (-C k)` that comes from none of the pairs in `𝓕`. -/
def Setting.Unexplained (setting : Setting I Z d k) (𝓕 : Finset (Pair I Z d k (k / 200))) (C : ℕ)
    (ψ : ZMod p → ZMod p → ℂ) (h : (ZMod p)[X]) : Prop :=
  ∃ ρ : Relation I d k, 2⁻¹ ^ (C * k) ≤ ‖ρ.term (derivatives ψ h)‖ ∧ ∀ P ∈ 𝓕, ¬ρ.Equivalent (setting.relation P h)

/-- The paper's `η₂` is `2 ^ (-pairThreshold d C)`. -/
abbrev pairThreshold (d C : ℕ) : ℕ :=
  1000 * (d + 1) * (localCost d C + d + localThreshold d C + 1) + localThreshold d C * 2

/-- **Lemma 16.5.** In almost every direction, a few pairs account for all the large relations of the derivatives. -/
theorem few_pairs_explain : ForLargeK fun d C k =>
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)) (Z : (ZMod p)[X]) (setting : Setting I Z d k)
      (ψ : ZMod p → ZMod p → ℂ), (∀ z x, ‖ψ z x‖ ≤ 1) →
      ∃ 𝓕 : Finset (Pair I Z d k (k / 200)), #𝓕 ≤ few k ∧ (∀ P ∈ 𝓕, ∀ P' ∈ 𝓕, P.Equivalent P' → P = P') ∧
        (directions Z k).pr (setting.Unexplained 𝓕 C ψ) ≤ 2⁻¹ ^ (C * k) := by
  for_large_k [has_dense_fits.comp fun d C => localCost d C + d + localThreshold d C,
    lists_give_few fun d C => (2 * 4 ^ pairThreshold d C) ^ 2 + 2 * (d + 2),
    .le fun d C => 2 ^ (16 * 8 ^ d * (C + 1) * (1000 * (d + 1))),
    .le fun d C => d * (2 * 4 ^ localThreshold d C) ^ 2 ^ d,
    .le fun d C => (d + 1) * (2 * 4 ^ pairThreshold d C) ^ (2 ^ d * 2)]
  intro d C k ⟨fits, count, large₁, large₂, large₃⟩ p _ I Z setting ψ hψ
  have short (z) :
      #(pairList (d + 1) (2⁻¹ ^ pairThreshold d C) (ψ z)) ≤ (2 * 4 ^ pairThreshold d C) ^ 2 + 2 * (d + 2) := by
    refine Nat.le_add_right_of_le (card_image_le.trans ?_)
    rw [card_product, ← sq]
    exact Nat.pow_le_pow_left (card_largeSpectrum_le (d := d + 1) (large₃.trans_lt setting.lt_prime) (hψ z)) 2
  obtain ⟨𝓕, all, card⟩ := setting.few_pairs (count p I setting.toIsConfiguration) (Nat.le_add_left _ _) short
  refine ⟨𝓕, card, all.distinct, le_of_not_gt fun dense => ?_⟩
  -- Suppose that many directions have an unexplained relation. These integrate to a pair, which is on the lists.
  have : Nonempty (Relation I d k) := ⟨.trivial I d k⟩
  choose! ρ large new using fun h (hh : setting.Unexplained 𝓕 C ψ h) => show ∃ _, _ from hh
  obtain ⟨G, Q, W, loc, dense, origin⟩ := setting.exists_local large₁ large₂ hψ dense.le ρ large
  obtain ⟨P, dvd, dense⟩ :=
    loc.exists_pair setting hψ (Nat.le_add_left _ _) (fits p I Z setting) (Nat.le_add_right _ _) dense
  obtain ⟨P', mem, same⟩ := all.complete P <| setting.isListed P hψ <| dense.trans <| Law.pr_mono _ fun h hh z hz hq =>
    hh.2 z hz hq ▸ (mem_largeSpectrum.1 (loc.correlates h hh.1 z hz (ne_zero_of_dvd_ne_zero hq (eval_dvd dvd)))).2
  -- So in some of those directions the relation is explained after all.
  obtain ⟨h, dir, hh, agree⟩ := Law.pr_pos_iff.1 (lt_of_lt_of_le (by positivity) dense)
  obtain ⟨unexplained, σ, near, entries⟩ := origin h hh
  refine new h unexplained P' mem <|
    (near.trans (Relation.equivalent_iff.2 fun z hz _ hq => ?_)).trans (setting.relation_equivalent same dir)
  rw [setting.relation_modulus P dir] at hq
  rw [setting.relation_poly P dir, entries z hz (ne_zero_of_dvd_ne_zero hq (eval_dvd dvd)), agree z hz hq]

end ShamirLeakage.Inverse
