import AlekhnovichSize.Definitions
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Divergence.Binary
import Shared.Probability.Entropy.BinaryCalculus
import Shared.LinearAlgebra.GrowthTactic

/-!
# Shannon's sphere-packing bound for the binary symmetric channel

A recipient that copes with only a fraction `2^(-RN)` of the noise patterns of length `N` must have `R` at most the capacity.
Moreover, it fails on the typical noise of any channel whose capacity is below `R`, and such noise occurs now and then on the true
channel too.

The paper replaces the set of patterns by a Hamming ball. Here both halves come from one lemma on typical noise.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Filter Finset Real Topology

variable {p q ε R : ℝ}

/-- Under the channel `p`, the typical noise of the channel `q` has probability `2^(-N (h(q) + KL(q ‖ p) ± ε))`. -/
theorem exists_pr_atypical_le (p0 : 0 < p) (p1 : p < 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (ε0 : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (κ : Type) [Fintype κ], ((bernoulliBits κ q).pr fun z => Fintype.card κ * ε <
      |logb 2 ((bernoulliBits κ p).mass z) + Fintype.card κ * (binaryEntropy q + binaryKL q p / log 2)|) ≤
        2 * 2 ^ (-(Fintype.card κ * c)) := by
  obtain ⟨γ, γ0, hγ⟩ := exists_pos_mul_lt ε0 |logb 2 p - logb 2 (1 - p)|
  refine ⟨2 * γ ^ 2 / log 2, div_pos (by positivity) log_two_pos, fun κ _ => ?_⟩
  have tail := hoeffding_binomial_abs q0 q1 (Fintype.card κ) γ0.le
  rw [← pr_bernoulli_hammingNorm q0 q1, exp_eq_two_rpow] at tail
  refine le_trans (Law.pr_mono _ fun z far => ?_) (tail.trans_eq (by congr 2; ring))
  have deviation : logb 2 ((bernoulliBits κ p).mass z) + Fintype.card κ * (binaryEntropy q + binaryKL q p / log 2) =
      (logb 2 p - logb 2 (1 - p)) * (hammingNorm z - Fintype.card κ * q) := by
    have := sub_pos.2 p1
    have := log_two_pos
    rw [mass_bernoulli_eq_pow p0.le p1.le, logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
      Nat.cast_sub hammingNorm_le_card_fintype, binaryKL_eq_sub_binaryEntropy q p0 p1, logb, logb]
    field_simp
    ring
  rw [deviation, abs_mul] at far
  by_contra! near
  linarith [mul_le_mul_of_nonneg_left near.le (abs_nonneg (logb 2 p - logb 2 (1 - p))),
    mul_le_mul_of_nonneg_left hγ.le (Fintype.card κ).cast_nonneg]

/-- The strong converse: above capacity, the chance of success is exponentially small. -/
theorem strong_converse (p0 : 0 < p) (p1 : p < 1) (above : capacity p < R) :
    ∃ c > (0 : ℝ), ∀ (κ : Type) [Fintype κ] (S : Finset (κ → F2)), (#S : ℝ) ≤ 2 ^ (Fintype.card κ * (1 - R)) →
      (bernoulliBits κ p).pr (· ∈ S) ≤ 3 * 2 ^ (-(Fintype.card κ * c)) := by
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > 0, R = capacity p + 2 * ε := ⟨(R - capacity p) / 2, by linarith, by ring⟩
  obtain ⟨c, c0, atypical⟩ := exists_pr_atypical_le p0 p1 p0.le p1.le ε0
  refine ⟨min c ε, lt_min c0 ε0, fun κ _ S small => ?_⟩
  specialize atypical κ
  rw [binaryKL_self, zero_div, add_zero] at atypical
  generalize bernoulliBits κ p = μ, Fintype.card κ = N at *
  let T := {z ∈ S | μ.mass z ≤ 2 ^ (N * (ε - binaryEntropy p))}
  have typical : μ.pr (· ∈ T) ≤ 2 ^ (-(N * ε)) := calc
    μ.pr (· ∈ T) ≤ #T * 2 ^ (N * (ε - binaryEntropy p)) :=
      (μ.pr_mem T).trans_le ((sum_le_sum fun z hz => (mem_filter.1 hz).2).trans_eq (by simp [T]))
    _ ≤ _ := (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le ..)).trans small) (by positivity)).trans_eq <| by
      rw [← rpow_add two_pos, capacity]
      congr 1
      ring
  have weaker {a : ℝ} (h : min c ε ≤ a) : (2 : ℝ) ^ (-(N * a)) ≤ 2 ^ (-(N * min c ε)) :=
    rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left h N.cast_nonneg))
  refine le_trans (μ.pr_le_add fun z hz => ?_) ((add_le_add atypical typical).trans ?_)
  · exact (lt_or_ge ..).imp_right fun h => mem_filter.2 ⟨hz, le_rpow_of_logb_le one_lt_two (by linarith [(abs_le.1 h).2])⟩
  · linarith [weaker (min_le_left ..), weaker (min_le_right ..)]

/-- Above the capacity of the channel `q`, the chance of failure on the channel `p` is at least about `2^(-N KL(q ‖ p))`. -/
theorem eventually_le_failure (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) (above : capacity q < R) (ε0 : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (κ : Type) [Fintype κ] (S : Finset (κ → F2)), Fintype.card κ = N → (#S : ℝ) ≤ 2 ^ (N * (1 - R)) →
      1 / 2 ≤ 2 ^ (N * (binaryKL q p / log 2 + ε)) * (bernoulliBits κ p).pr (· ∉ S) := by
  classical
  obtain ⟨a, a0, inside⟩ := strong_converse q0 q1 above
  obtain ⟨b, b0, atypical_p⟩ := exists_pr_atypical_le p0 p1 q0.le q1.le (half_pos ε0)
  obtain ⟨c, c0, atypical_q⟩ := exists_pr_atypical_le q0 q1 q0.le q1.le (half_pos ε0)
  have tiny {a : ℝ} (a0 : 0 < a) : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (-(N * a)) ≤ 1 / 14 := by growth
  filter_upwards [tiny a0, tiny b0, tiny c0] with N ha hb hc κ _ S hN small
  specialize inside κ S (by rwa [hN])
  specialize atypical_p κ
  specialize atypical_q κ
  rw [hN] at inside atypical_p atypical_q
  rw [binaryKL_self, zero_div, add_zero] at atypical_q
  have pos (z) : 0 < (bernoulliBits κ p).mass z := by
    rw [mass_bernoulli_eq_pow p0.le p1.le]
    exact mul_pos (pow_pos p0 _) (pow_pos (sub_pos.2 p1) _)
  generalize bernoulliBits κ p = μ, bernoulliBits κ q = ν at *
  -- Half of the noise of the channel `q` lies outside `S` and is not much less likely on the channel `p`.
  let Good (z : κ → F2) := z ∉ S ∧ ν.mass z ≤ 2 ^ (N * (binaryKL q p / log 2 + ε)) * μ.mass z
  have most : ν.pr (¬Good ·) ≤ 1 / 2 := by
    refine le_trans (ν.pr_le_add fun z bad => ?_)
      ((add_le_add inside ((ν.pr_or_le ..).trans (add_le_add atypical_p atypical_q))).trans (by linarith))
    contrapose! bad
    refine ⟨bad.1, ?_⟩
    rw [← two_rpow_logb (pos z), ← rpow_add two_pos]
    exact le_rpow_of_logb_le one_lt_two (by linarith [(abs_le.1 bad.2.1).1, (abs_le.1 bad.2.2).2])
  refine le_trans (b := ν.pr Good) (by linarith [ν.pr_not Good]) ?_
  rw [Law.pr_eq_sum, Law.pr_eq_sum, mul_sum]
  exact (sum_le_sum fun z hz => (mem_filter.1 hz).2.2).trans (sum_le_sum_of_subset_of_nonneg
    (fun z hz => mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.1⟩) fun z _ _ => mul_nonneg (by positivity) (pos z).le)

/-- Up to a factor `2^(εN)`: the set `S` holds a fraction `2^(-RN)` of the noise patterns of length `N`, the noise of the
channel `p` lies in it with constant probability, and it lies outside with probability `2^(-EN)`. -/
structure DecodingRegion (p R E ε : ℝ) {κ : Type} [Fintype κ] (S : Finset (κ → F2)) : Prop where
  small : (#S : ℝ) ≤ 2 ^ (Fintype.card κ * (1 - (R - ε)))
  likely : 2 ^ (-(Fintype.card κ * ε)) ≤ (bernoulliBits κ p).pr (· ∈ S)
  reliable : (bernoulliBits κ p).pr (· ∉ S) ≤ 2 ^ (-(Fintype.card κ * (E - ε)))

section
variable {l : Filter ℕ} [l.NeBot] {κ : ℕ → Type} [∀ i, Fintype (κ i)] {E : ℝ} (p0 : 0 < p) (p1 : p < 1)
  (long : Tendsto (fun i => Fintype.card (κ i)) l atTop)
  (regions : ∀ ε > 0, ∀ᶠ i in l, ∃ S : Finset (κ i → F2), DecodingRegion p R E ε S)
include p0 p1 long regions

/-- The rate is at most the capacity. -/
theorem rate_le_capacity : R ≤ capacity p := by
  by_contra! above
  obtain ⟨R', above, below⟩ := _root_.exists_between above
  obtain ⟨c, c0, converse⟩ := strong_converse p0 p1 above
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε, 0 < ε ∧ ε ≤ R - R' ∧ ε ≤ c / 2 :=
    ⟨_, lt_min (sub_pos.2 below) (half_pos c0), min_le_left .., min_le_right ..⟩
  obtain ⟨i, ⟨S, hS⟩, big⟩ := ((regions ε ε0).and (long.eventually (show ∀ᶠ N : ℕ in atTop, 8 ≤ N * c by growth))).exists
  have N0 := (Fintype.card (κ i)).cast_nonneg (α := ℝ)
  have := logb_two_le_logb_two (by positivity) (hS.likely.trans (converse _ S
    (hS.small.trans (rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (by linarith) N0)))))
  rw [logb_mul (by norm_num) (by positivity), logb_two_two_rpow, logb_two_two_rpow] at this
  linarith [logb_two_le_self (x := 3) (by norm_num), mul_le_mul_of_nonneg_left ε2 N0]

/-- The exponent of failure is at most the divergence from any channel whose capacity is below the rate. -/
theorem exponent_le_divergence (q0 : 0 < q) (q1 : q < 1) (above : capacity q < R) : E ≤ binaryKL q p / log 2 := by
  by_contra! gap
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε, 0 < ε ∧ ε ≤ (R - capacity q) / 2 ∧ ε ≤ (E - binaryKL q p / log 2) / 3 :=
    ⟨min _ _, lt_min (by linarith) (by linarith), min_le_left .., min_le_right ..⟩
  obtain ⟨i, ⟨S, hS⟩, fails, big⟩ := ((regions ε ε0).and (long.eventually
    ((eventually_le_failure (R := R - ε) p0 p1 q0 q1 (by linarith) ε0).and (show ∀ᶠ N : ℕ in atTop, 2 ≤ N * ε by growth)))).exists
  have := logb_two_le_logb_two one_half_pos
    ((fails _ S rfl hS.small).trans (mul_le_mul_of_nonneg_left hS.reliable (by positivity)))
  rw [← rpow_add two_pos, logb_two_two_rpow, logb_one_div, logb_two_two] at this
  linarith [mul_le_mul_of_nonneg_left ε2 (Fintype.card (κ i)).cast_nonneg]

end

/-- **The sphere-packing bound,** in the form (A.2). -/
theorem spherePacking_of_regions {l : Filter ℕ} [l.NeBot] {κ : ℕ → Type} [∀ i, Fintype (κ i)] {α φ : ℝ} (p0 : 0 < p)
    (p1 : p ≤ 1 / 2) (α0 : 0 < α) (long : Tendsto (fun i => Fintype.card (κ i)) l atTop)
    (regions : ∀ ε > 0, ∀ᶠ i in l, ∃ S : Finset (κ i → F2), DecodingRegion p (1 / α) (φ / α) ε S) : SpherePacking φ α p := by
  have rate := rate_le_capacity p0 (by linarith) long regions
  have R0 : 0 < 1 / α := by positivity
  unfold capacity at rate
  -- `p'` is the noise level at which the capacity equals the rate.
  obtain ⟨p', lo, hi, eq⟩ := exists_binaryEntropy_eq (y := 1 - 1 / α) (by linarith [binaryEntropy_nonneg p0.le (by linarith)])
    (by linarith)
  have le : p ≤ p' := not_lt.1 fun lt => by linarith [binaryEntropy_lt_binaryEntropy lo lt p1]
  have lt : p' < 1 / 2 := hi.lt_of_ne (by rintro rfl; linarith [binaryEntropy_half])
  refine ⟨p', le, lt, by rw [capacity, eq, sub_sub_cancel, mul_one_div_cancel α0.ne'], (div_le_iff₀' α0).1 ?_⟩
  have continuous : ContinuousAt (fun q => binaryKL q p / log 2) p' := by
    simp only [binaryKL_eq_sub_binaryEntropy _ p0 (by linarith)]
    fun_prop
  refine ge_of_tendsto (x := 𝓝[>] p') (continuous.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT lt] with q ⟨hq, half⟩
  exact exponent_le_divergence p0 (by linarith) long regions (by linarith) (by linarith)
    (by rw [capacity]; linarith [binaryEntropy_lt_binaryEntropy lo hq half.le])

end AlekhnovichSize.FewVectors
