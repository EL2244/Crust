import DelsarteLimit.Codes.Rectangles
import DelsarteLimit.Codes.Typical

/-! # The distances are unbiased modulo `p` (Theorem 13.1, Steps 1 to 4)

Five kinds of triples `(x, y, ξ)` contribute to the bias:

* those in rectangles of small bias, whose total mass is about `1`;
* those in the other rectangles, which the kernel `G` of the lowest frequency bounds;
* those with `x` atypical, and those with `y` atypical, which a kernel `T` and its transpose bound;
* the typical triples with `x = y`.

The sums of the kernels are exponentially small because the code is at most binomial. The equal pairs are exponentially
rare beyond the Elias–Bassalygo distance, and for large `p` this outweighs the size of their terms. -/

noncomputable section

open Finset Real Filter

namespace DelsarteLimit

variable {p N : ℕ} [Fact p.Prime] {m : ZMod p} {ρ a B M Γ R : ℝ} {G T : Bool → Bool → ℝ} {f g : (Fin N → Bool) → ℂ}

/-- The Fourier coefficient at frequency `m` of the distances in the window around `x₀ N`, *twisted* by a phase `f` on
the first word and a phase `g` on the second. -/
def twistedSum (code : Finset (Fin N → Bool)) (m : ZMod p) (x₀ : ℝ) (f g : (Fin N → Bool) → ℂ) : ℂ :=
  pairSum code fun x y => f x * g y *
    ((x₀ ^ hammingDist x y * (1 - x₀) ^ (N - hammingDist x y) : ℝ) * ZMod.stdAddChar (m * hammingDist x y : ZMod p))

/-- Whatever the phases, the distances around `x₀ N` have bias at most `C` at frequency `m`. The unit `|code|² / 2^N` is
what the window would hold for a random code. -/
def DistanceBiasAtMost (code : Finset (Fin N → Bool)) (m : ZMod p) (x₀ C : ℝ) : Prop :=
  ∀ f g : (Fin N → Bool) → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → ‖twistedSum code m x₀ f g‖ ≤ #code ^ 2 / 2 ^ N * C

theorem DistanceBiasAtMost.mono {code : Finset (Fin N → Bool)} {x₀ C C' : ℝ} (h : DistanceBiasAtMost code m x₀ C)
    (le : C ≤ C') : DistanceBiasAtMost code m x₀ C' :=
  fun f g hf hg => (h f g hf hg).trans (mul_le_mul_of_nonneg_left le (by positivity))

/-! ## The five contributions -/

section

variable (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (ha : 0 ≤ a) (hB : 0 < B) (hM : 0 < M)
  (spreads : ∀ S T : Finset (Fin N → ZMod p), BiasAtLeast (-2 * m) S T a → BiasAtLeast 1 S T B⁻¹)
  (hG : Majorizes G (powerKernel (ZMod.stdAddChar (1 : ZMod p)))) (hΓ : ∀ u, G u u ≤ Γ) (hT : DetectsAtypical ρ M T)
  (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (code : Finset (Fin N → Bool))

include hρ ha hB hM spreads hG hΓ hT hf hg

/-- The contributions for one centre. -/
theorem norm_pairSum_biasTerm_le (ξ : Fin N → Bool) : ‖pairSum code (biasTerm ρ m f g ξ)‖ ≤
    pairSum code (fun x y => (N + 1) ^ 2 * (a * kernelTerm ρ 1 ξ x y + B * kernelTerm ρ G ξ x y) +
      (kernelTerm ρ T ξ x y + kernelTerm ρ (flip T) ξ x y)) +
    ∑ x ∈ code, M ^ N * (1 + (N + 1) ^ 2 * (a + B * Γ ^ N)) * noiseMass ρ ξ x := by
  have Γ_nonneg := (hG.nonneg true true).trans (hΓ true)
  have mass := noiseMass_pos hρ ξ
  refine norm_pairSum_le code (fun x => noiseMass ρ ξ x ≤ M ^ N) (norm_sum_biasTerm_le hρ ha hB spreads hG hf hg)
    (fun x y atypical => (norm_biasTerm_le hρ hf hg x y).trans (hT.mass_le hρ atypical)) (fun x typical => ?_)
    (fun x y => ?_) (fun x y => ?_) fun x => mul_nonneg (by positivity) (mass x).le
  · -- A typical word paired with itself.
    have pos := mass x
    have small : tensor G (centred ξ x) (centred ξ x) ≤ Γ ^ N :=
      (Finset.prod_le_prod₀ (fun _ _ => hG.nonneg _ _) fun _ _ => hΓ _).trans (by simp)
    rw [kernelTerm_one, kernelTerm]
    calc _ ≤ noiseMass ρ ξ x * (1 + (N + 1) ^ 2 * (a + B * tensor G (centred ξ x) (centred ξ x))) * noiseMass ρ ξ x :=
          by linarith [norm_biasTerm_le (m := m) (ξ := ξ) hρ hf hg x x]
      _ ≤ noiseMass ρ ξ x * (1 + (N + 1) ^ 2 * (a + B * Γ ^ N)) * noiseMass ρ ξ x := by gcongr
      _ ≤ _ := by gcongr
  · have := kernelTerm_nonneg (ξ := ξ) (G := 1) hρ (fun _ _ => zero_le_one) x y
    have := kernelTerm_nonneg (ξ := ξ) hρ hG.nonneg x y
    positivity
  · exact add_nonneg (kernelTerm_nonneg hρ hT.nonneg x y) (kernelTerm_nonneg hρ (fun u v => hT.nonneg v u) x y)

/-- The contributions summed over all centres. -/
theorem norm_twistedSum_le : ‖twistedSum code m (2 * ρ * (1 - ρ)) f g‖ ≤
    (N + 1) ^ 2 * (a * kernelSum code ρ 1 + B * kernelSum code ρ G) + (kernelSum code ρ T + kernelSum code ρ (flip T)) +
      M ^ N * (1 + (N + 1) ^ 2 * (a + B * Γ ^ N)) * #code := by
  have centres : twistedSum code m (2 * ρ * (1 - ρ)) f g = ∑ ξ, pairSum code (biasTerm ρ m f g ξ) := by
    rw [sum_pairSum]
    simp only [twistedSum, biasTerm, ← mul_sum, ← sum_mul, ← Complex.ofReal_sum, sum_noiseMass_mul]
  rw [centres]
  refine (norm_sum_le_of_le _ fun ξ _ => norm_pairSum_biasTerm_le hρ ha hB hM spreads hG hΓ hT hf hg code ξ).trans_eq ?_
  simp only [kernelSum, pairSum, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := noiseMass ρ)]
  simp only [sum_noiseMass, sum_const, nsmul_eq_mul, mul_one]

end

/-! ## Each of them is exponentially small -/

/-- Inequality (13.3), with the terms of the equal pairs included. This is the one use of the code's rate. -/
theorem equal_pairs_le {code : Finset (Fin N → Bool)} {b q : ℝ} (hM : 0 < M) (hΓ : 1 ≤ Γ) (ha : a ≤ 1) (hb : 1 ≤ b)
    (large : (2 : ℝ) ^ (R * N) ≤ #code) (hq : b * (2 * M / 2 ^ R * Γ) ≤ q) :
    M ^ N * (1 + (N + 1) ^ 2 * (a + b ^ N * Γ ^ N)) * #code ≤ 3 * (N + 1) ^ 2 * (#code ^ 2 / 2 ^ N * q ^ N) := by
  have many : (1 : ℝ) ≤ (N + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)
  have big : 1 ≤ b ^ N * Γ ^ N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ hΓ)
  have three : 1 + (N + 1) ^ 2 * (a + b ^ N * Γ ^ N) ≤ 3 * (N + 1) ^ 2 * (b ^ N * Γ ^ N) := by
    linarith [one_le_mul_of_one_le_of_one_le many big, mul_le_mul_of_nonneg_left (ha.trans big) (sq_nonneg (N + 1 : ℝ))]
  have Γ_pos : 0 < Γ := by linarith
  have b_pos : 0 < b := by linarith
  have two : (0 : ℝ) < 2 ^ R := rpow_pos_of_pos two_pos R
  rw [rpow_mul zero_le_two, rpow_natCast] at large
  calc _ ≤ M ^ N * (3 * (N + 1) ^ 2 * (b ^ N * Γ ^ N)) * #code := by gcongr
    _ = 3 * (N + 1) ^ 2 * ((2 ^ R) ^ N * #code / 2 ^ N * (b * (2 * M / 2 ^ R * Γ)) ^ N) := by
      simp only [div_pow, mul_pow]
      field_simp
    _ ≤ _ := by rw [sq (#code : ℝ)]; gcongr

/-! The hypotheses say that most words are typical, that is, have mass at most `M^N`, and that `M` is small enough for
the equal pairs to be rare. -/

variable (hm : -2 * m ≠ 0) (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hM : 0 < M)
  (typical : -binEntropy ρ < log M)
  (rare : 2 * M / 2 ^ R * (1 + ‖ZMod.stdAddChar (1 : ZMod p) - 1‖) < 1)

include hm hρ hM typical rare

/-- A code that is at most `K` times binomial has bias about `K q^N`, for some `q < 1`. -/
theorem exists_bias_le_pow : ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool),
    (2 : ℝ) ^ (R * N) ≤ #code → ∀ K ≥ 0, AtMostBinomial N (distanceDistribution code) K →
    DistanceBiasAtMost code m (2 * ρ * (1 - ρ)) (7 * (N + 1) ^ 2 * (K + 1) * q ^ N) := by
  obtain ⟨G, hG, G_small, hΓ⟩ := exists_lowest_kernel hρ (AddChar.norm_apply ZMod.stdAddChar (1 : ZMod p))
    (mt ZMod.stdAddChar_eq_one_iff.1 one_ne_zero)
  obtain ⟨T, hT, T_small⟩ := exists_atypical_kernel hρ hM typical
  have Γ_ge : 1 ≤ 1 + ‖ZMod.stdAddChar (1 : ZMod p) - 1‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 1 + ‖ZMod.stdAddChar (1 : ZMod p) - 1‖ = Γ at rare hΓ Γ_ge
  -- We can afford to lose a factor `b^N` in Lemma 12.1. Then `q` is the slowest of the rates of decay that remain.
  obtain ⟨b, hb, b_lt⟩ := _root_.exists_between (max_lt one_pos (max_lt G_small.lt_one rare))
  obtain ⟨b_pos, b_kernel, b_equal⟩ : 0 < b ∧ kernelMean ρ G < b ∧ 2 * M / 2 ^ R * Γ < b := by
    simpa only [max_lt_iff] using hb
  obtain ⟨ζ, hζ, spreads⟩ := bias_spreads p Fact.out (-log b) (neg_pos.2 (log_neg b_pos b_lt))
  obtain ⟨q, hq, q_lt⟩ := _root_.exists_between (max_lt (max_lt T_small.lt_one (exp_lt_one_iff.2 (neg_lt_zero.2 hζ)))
    (max_lt ((div_lt_one b_pos).2 b_kernel) ((div_lt_one b_pos).2 b_equal)))
  simp only [max_lt_iff, ← inv_mul_eq_div b] at hq
  obtain ⟨⟨q_atypical, q_unbiased⟩, q_biased, q_equal⟩ := hq
  have q_pos := (exp_pos _).trans q_unbiased
  refine ⟨q, ⟨q_pos, q_lt⟩, spreads.mono fun N spreads code large K hK binomial f g hf hg => ?_⟩
  replace spreads (S T : Finset (Fin N → ZMod p)) (h : BiasAtLeast (-2 * m) S T (exp (-ζ) ^ N)) :
      BiasAtLeast 1 S T (b⁻¹ ^ N)⁻¹ := by
    have := spreads S T _ hm (by rwa [mul_comm (-ζ), exp_nat_mul])
    rwa [neg_neg, mul_comm (log b), exp_nat_mul, exp_log b_pos, ← inv_inv (b ^ N), ← inv_pow] at this
  -- Each of the four kernels contributes at most `V`, and the equal pairs at most `3 (N + 1)² V`.
  obtain ⟨V, hV⟩ : ∃ V, V = #code ^ 2 / 2 ^ N * (K + 1) * q ^ N := ⟨_, rfl⟩
  have kernel {G : Bool → Bool → ℝ} {r : ℝ} (hr : 0 < r) (hG : FavoursEqual ρ G) (le : r * kernelMean ρ G ≤ q) :
      r ^ N * kernelSum code ρ G ≤ V := by
    rw [← le_div_iff₀' (pow_pos hr N), hV, mul_div_assoc, ← div_pow]
    exact binomial.kernelSum_le hK hG ((le_div_iff₀' hr).2 le)
  have unbiased := kernel (exp_pos (-ζ)) (favoursEqual_one hρ) (by simpa [kernelMean_one] using q_unbiased.le)
  have biased := kernel (inv_pos.2 b_pos) G_small.toFavoursEqual q_biased.le
  have first := binomial.kernelSum_le hK T_small.toFavoursEqual q_atypical.le
  have second := binomial.kernelSum_le hK T_small.flip ((kernelMean_flip ρ T).trans_le q_atypical.le)
  have equal := equal_pairs_le hM Γ_ge (pow_le_one₀ (n := N) (exp_pos _).le (q_unbiased.trans q_lt).le)
    ((one_le_inv₀ b_pos).2 b_lt.le) large q_equal.le
  have nonneg : 0 ≤ #code ^ 2 / 2 ^ N * q ^ N := by positivity
  have le_V : #code ^ 2 / 2 ^ N * q ^ N ≤ V := by linarith [mul_nonneg hK nonneg]
  have many : (1 : ℝ) ≤ (N + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)
  calc _ ≤ _ := norm_twistedSum_le hρ (by positivity) (by positivity) hM spreads hG hΓ hT hf hg code
    _ ≤ 7 * (N + 1) ^ 2 * V := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add unbiased biased) (zero_le_one.trans many),
        mul_le_mul_of_nonneg_left le_V (zero_le_one.trans many), mul_le_mul_of_nonneg_left many (nonneg.trans le_V)]
    _ = _ := by rw [hV]; ring

/-- Inequality (13.5). A code that is nearly at most binomial has an exponentially small bias. -/
theorem exists_bias_le_exp : ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool), (2 : ℝ) ^ (R * N) ≤ #code →
    ∀ K ∈ Set.Icc 0 (exp (c * N)), AtMostBinomial N (distanceDistribution code) K →
    DistanceBiasAtMost code m (2 * ρ * (1 - ρ)) (exp (-2 * c * N)) := by
  obtain ⟨q, ⟨q_pos, q_lt⟩, decay⟩ := exists_bias_le_pow hm hρ hM typical rare
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, q = exp (-4 * c) :=
    ⟨-log q / 4, by linarith [log_neg q_pos q_lt], (exp_log q_pos).symm.trans (congrArg _ (by ring))⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [decay, eventually_poly_le_exp 14 2 hc] with N decay poly code large K ⟨K₀, hK⟩ binomial
  have excess : K + 1 ≤ 2 * exp (c * N) := by linarith [one_le_exp (by positivity : 0 ≤ c * N)]
  have few : 7 * (N + 1) ^ 2 ≤ exp (c * N) / 2 := by linarith
  refine (decay code large K K₀ binomial).mono ?_
  calc _ ≤ exp (c * N) / 2 * (2 * exp (c * N)) * exp (-4 * c) ^ N := by gcongr ?_ * ?_ * _
    _ = exp (c * N + c * N + N * (-4 * c)) := by rw [exp_add, exp_add, exp_nat_mul]; ring
    _ = _ := congrArg exp (by ring)

end DelsarteLimit
