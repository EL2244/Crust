import DelsarteLimit.Codes.Twisted

/-! # A code has no ripple of frequency `2 π m / p`, nor one nearby (Theorem 13.1)

A ripple is a twisted sum with no phases. Moving to a nearby weight and frequency multiplies each pair by a linear
combination of phases `f(x) g(y)`, whose coefficients are not too large in total (Step 5). The ripple stays faint, since
the bias is exponentially small whatever the phases. -/

noncomputable section

open Finset Real Filter Topology

namespace DelsarteLimit

variable {N : ℕ} {code : Finset (Fin N → Bool)}

/-- The strength of a code's ripple, as a sum over pairs of codewords. -/
theorem ripple_distanceDistribution (ne : code.Nonempty) (x θ : ℝ) :
    #code ^ 2 / 2 ^ N * ripple N (distanceDistribution code) x θ = ‖pairSum code fun u v =>
      (x * Complex.exp (θ * Complex.I)) ^ hammingDist u v * (1 - x : ℂ) ^ (N - hammingDist u v)‖ := by
  have pos : (0 : ℝ) < #code := by exact_mod_cast ne.card_pos
  rw [pairSum_hammingDist code fun w => (x * Complex.exp (θ * Complex.I)) ^ w * (1 - x : ℂ) ^ (N - w), ripple,
    ← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ #code ^ 2 / 2 ^ N), ← Complex.norm_real, ← norm_mul, mul_sum]
  refine congrArg _ (sum_congr rfl fun w hw => ?_)
  have choose_pos : (0 : ℝ) < N.choose w := by exact_mod_cast Nat.choose_pos (mem_Icc.1 hw).2
  have e : #code ^ 2 / 2 ^ N * (N.choose w * x ^ w * (1 - x) ^ (N - w) *
      (distanceDistribution code w / binomialEntry N (distanceDistribution code) w)) =
      #{pair ∈ code ×ˢ code | hammingDist pair.1 pair.2 = w} * x ^ w * (1 - x) ^ (N - w) := by
    rw [binomialEntry, size_distanceDistribution, distanceDistribution]
    field_simp
  rw [← mul_assoc, ← Complex.ofReal_mul, e, mul_assoc (w : ℂ), Complex.exp_nat_mul, mul_pow]
  push_cast
  ring

/-- Expand `A^d B^(N - d)` in products of a sign that depends on `x` and a sign that depends on `y`. A sum that is small
whatever the phases therefore stays small when its terms are multiplied by this factor. -/
theorem norm_pairSum_pow_mul_le {F : (Fin N → Bool) → (Fin N → Bool) → ℂ} {C : ℝ}
    (h : ∀ f g : (Fin N → Bool) → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖pairSum code fun x y => f x * g y * F x y‖ ≤ C) (A B : ℂ) :
    ‖pairSum code fun x y => A ^ hammingDist x y * B ^ (N - hammingDist x y) * F x y‖ ≤
      (‖(B - A) / 2‖ + ‖(B + A) / 2‖) ^ N * C := by
  let c (k : Bool) := bif k then (B - A) / 2 else (B + A) / 2
  let sign (k u : Bool) : ℂ := bif k && u then -1 else 1
  have bounded (k x : Fin N → Bool) : ‖∏ l, sign (k l) (x l)‖ ≤ 1 := by
    rw [norm_prod]
    exact (prod_eq_one fun l _ => by cases k l <;> cases x l <;> simp [sign]).le
  have expand (x y : Fin N → Bool) : A ^ hammingDist x y * B ^ (N - hammingDist x y) =
      ∑ k : Fin N → Bool, (∏ l, c (k l)) * ((∏ l, sign (k l) (x l)) * ∏ l, sign (k l) (y l)) := by
    simp only [← prod_mul_distrib]
    rw [← prod_ite_eq_pow, ← Fintype.prod_sum fun l k => c k * (sign k (x l) * sign k (y l))]
    exact prod_congr rfl fun l _ => by cases x l <;> cases y l <;> simp [c, sign] <;> ring
  calc _ = ‖∑ k : Fin N → Bool, (∏ l, c (k l)) *
          pairSum code fun x y => (∏ l, sign (k l) (x l)) * (∏ l, sign (k l) (y l)) * F x y‖ := by
        simp only [expand, sum_mul]
        rw [← sum_pairSum]
        simp only [pairSum, mul_sum, mul_assoc]
    _ ≤ ∑ k : Fin N → Bool, (∏ l, ‖c (k l)‖) * C :=
      norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (norm_prod _ _).le (h _ _ (bounded k) (bounded k))
    _ = _ := by rw [← sum_mul, ← Fintype.sum_pow fun k => ‖c k‖, Fintype.sum_bool]; rfl

theorem stdAddChar_natCast {p : ℕ} [NeZero p] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod p) = Complex.exp ((2 * π * k / p : ℝ) * Complex.I) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

/-- Step 5. A bound on the bias at one weight and frequency nearly bounds the ripples at all nearby ones. -/
theorem ripple_le_of_bias {p : ℕ} [Fact p.Prime] {x₀ c : ℝ} (hx₀ : x₀ ∈ Set.Ioo 0 1) (m : ℕ) (hc : 0 < c) :
    ∃ r > 0, ∀ {N : ℕ} {code : Finset (Fin N → Bool)} {C x θ : ℝ}, code.Nonempty →
      DistanceBiasAtMost code (m : ZMod p) x₀ C → |x - x₀| < r → |θ - 2 * π * m / p| < r →
      ripple N (distanceDistribution code) x θ ≤ exp (c * N) * C := by
  -- The terms at `(x, θ)` differ from those at `(x₀, 2 π m / p)` by powers of `A` and `B`, which are close to `1`.
  have A_ne : x₀ * ZMod.stdAddChar (m : ZMod p) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hx₀.1.ne') (stdAddChar_natCast (p := p) m ▸ Complex.exp_ne_zero _)
  have B_ne : (1 - x₀ : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hx₀.2).ne'
  let A (s : ℝ × ℝ) : ℂ := s.1 * Complex.exp (s.2 * Complex.I) / (x₀ * ZMod.stdAddChar (m : ZMod p))
  let B (s : ℝ × ℝ) : ℂ := (1 - s.1) / (1 - x₀)
  obtain ⟨r, hr, near⟩ :
      ∃ r > 0, ∀ ⦃s⦄, dist s (x₀, 2 * π * m / p) < r → ‖(B s - A s) / 2‖ + ‖(B s + A s) / 2‖ < exp c := by
    have cont : Continuous fun s => ‖(B s - A s) / 2‖ + ‖(B s + A s) / 2‖ := by simp only [A, B]; fun_prop
    have hA : A (x₀, 2 * π * m / p) = 1 := by simp only [A]; rw [← stdAddChar_natCast, div_self A_ne]
    have hB : B (x₀, 2 * π * m / p) = 1 := div_self B_ne
    exact Metric.eventually_nhds_iff.1 ((cont.tendsto _).eventually (gt_mem_nhds (by simpa [hA, hB] using hc)))
  refine ⟨r, hr, fun {N code C x θ} ne bias hx hθ => ?_⟩
  have close := near (s := (x, θ)) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hx hθ)
  have factors (w : ℕ) :
      A (x, θ) ^ w * B (x, θ) ^ (N - w) * ((x₀ ^ w * (1 - x₀) ^ (N - w) : ℝ) * ZMod.stdAddChar (m * w : ZMod p)) =
        (x * Complex.exp (θ * Complex.I)) ^ w * (1 - x : ℂ) ^ (N - w) := by
    have hA : A (x, θ) * _ = x * Complex.exp (θ * Complex.I) := div_mul_cancel₀ _ A_ne
    have hB : B (x, θ) * _ = (1 - x : ℂ) := div_mul_cancel₀ _ B_ne
    rw [← hA, ← hB, mul_comm (m : ZMod p), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    simp only [mul_pow]
    push_cast
    ring
  have moved := norm_pairSum_pow_mul_le bias (A (x, θ)) (B (x, θ))
  simp only [factors] at moved
  rw [← ripple_distanceDistribution ne] at moved
  have pos : (0 : ℝ) < #code := by exact_mod_cast ne.card_pos
  have nonneg := (norm_nonneg _).trans (bias 0 0 (by simp) (by simp))
  refine le_of_mul_le_mul_left (moved.trans ?_) (by positivity)
  rw [mul_left_comm _ (exp _), mul_comm c, exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) close.le N) nonneg

/-- Beyond the Elias–Bassalygo distance, most words have mass below `M^N` for some `M < 2^(R - 1)` that does not depend
on the distance. -/
theorem BeyondElias.exists_mass {R x₁ : ℝ} (h : BeyondElias R x₁) :
    ∃ M > 0, 2 * M / 2 ^ R < 1 ∧ ∀ x ∈ Set.Icc x₁ (1 / 2),
      ∃ ρ ∈ Set.Ioc 0 (1 / 2), x = 2 * ρ * (1 - ρ) ∧ -binEntropy ρ < log M := by
  obtain ⟨ρ₁, ⟨pos, half⟩, rfl, entropy⟩ := h
  obtain ⟨t, ht, ht'⟩ := _root_.exists_between entropy
  refine ⟨2 ^ (-t), rpow_pos_of_pos two_pos _, ?_, fun x hx => ?_⟩
  · have := rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 1 + -t < R)
    rwa [rpow_add two_pos, rpow_one, ← div_lt_one (rpow_pos_of_pos two_pos _)] at this
  · have sq := sq_sqrt (by linarith [hx.2] : 0 ≤ 1 - 2 * x)
    have le : √(1 - 2 * x) ≤ 1 - 2 * ρ₁ := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by linarith [hx.1])
    have nonneg := sqrt_nonneg (1 - 2 * x)
    obtain ⟨ρ, ge, le, e⟩ : ∃ ρ, ρ₁ ≤ ρ ∧ ρ ≤ 1 / 2 ∧ x = 2 * ρ * (1 - ρ) :=
      ⟨(1 - √(1 - 2 * x)) / 2, by linarith, by linarith, by linarith⟩
    have mono := binEntropy_strictMonoOn.monotoneOn ⟨pos.le, by linarith⟩ ⟨pos.le.trans ge, by linarith⟩ ge
    refine ⟨ρ, ⟨pos.trans_le ge, le⟩, e, ?_⟩
    rw [log_rpow two_pos]
    linarith [(lt_div_iff₀ (log_pos one_lt_two)).1 ht']

/-- **Theorem 13.1.** -/
theorem codes_are_unbiased : CodesAreUnbiased := by
  intro R _ x₁ x₂ elias hx₂
  obtain ⟨M, hM, rare, radius⟩ := elias.exists_mass
  -- The prime must be odd, and so large that the rarity of the equal pairs outweighs the size of their terms.
  have slow : ∀ᶠ p : ℕ in atTop, 2 * M / 2 ^ R * (1 + ‖Complex.exp ((2 * π / p : ℝ) * Complex.I) - 1‖) < 1 := by
    have cont : Continuous fun θ : ℝ => 2 * M / 2 ^ R * (1 + ‖Complex.exp (θ * Complex.I) - 1‖) := by fun_prop
    have angle := tendsto_const_div_atTop_nhds_zero_nat (2 * π)
    exact ((cont.tendsto 0).comp angle).eventually (gt_mem_nhds (by simpa using rare))
  filter_upwards [slow, eventually_gt_atTop 2] with p slow odd prime x₀ hx₀ m hm
  have := Fact.mk prime
  have frequency : -2 * (m : ZMod p) ≠ 0 := by
    have two : ((2 : ℕ) : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).1 fun h => odd.not_ge (Nat.le_of_dvd two_pos h)
    exact mul_ne_zero (neg_ne_zero.2 (by exact_mod_cast two)) (mt (ZMod.natCast_eq_zero_iff _ _).1 hm)
  -- Steps 1 to 4: the bias at `x₀` is exponentially small.
  obtain ⟨ρ, hρ, rfl, typical⟩ := radius x₀ ⟨hx₀.1, hx₀.2.trans hx₂.le⟩
  obtain ⟨c, hc, unbiased⟩ := exists_bias_le_exp (R := R) frequency hρ hM typical
    (by rwa [← Nat.cast_one (R := ZMod p), stdAddChar_natCast, Nat.cast_one, mul_one])
  -- Step 5: so are the ripples nearby.
  have inside : 2 * ρ * (1 - ρ) ∈ Set.Ioo 0 1 :=
    ⟨mul_pos (mul_pos two_pos hρ.1) (by linarith [hρ.2]), by linarith [hx₀.2]⟩
  obtain ⟨r, hr, nearby⟩ := ripple_le_of_bias (p := p) inside m hc
  obtain ⟨c', c'_pos, lt⟩ := _root_.exists_between (lt_min hc hr)
  obtain ⟨lt_c, lt_r⟩ := lt_min_iff.1 lt
  refine ⟨c', c'_pos, unbiased.mono fun N unbiased code large binomial x θ hx hθ => ?_⟩
  have ne : code.Nonempty := card_pos.1 (by exact_mod_cast (rpow_pos_of_pos two_pos _).trans_le large)
  have slower := mul_le_mul_of_nonneg_right lt_c.le N.cast_nonneg
  have bias := unbiased code large _ ⟨(exp_pos _).le, exp_le_exp.2 slower⟩ binomial
  refine (nearby ne bias (hx.trans_lt lt_r) (hθ.trans_lt lt_r)).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith

end DelsarteLimit
