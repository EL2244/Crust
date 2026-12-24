import GowersFour.Correlation.Norms
/-!
# From the norm to the test, and from correlation to agreement

These are the two translations in the proof of Corollary 1.2.
-/

noncomputable section

open BigOperators Law ComplexConjugate

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Fintype G]

theorem sum_phase (s : ZMod p) : ∑ t, ω (t * s) = if s = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift s (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite, Nat.cast_zero]

/-- A distribution that favours zero has a large nontrivial Fourier coefficient. -/
theorem exists_biased_phase (μ : Law (ZMod p)) {ε : ℝ} (pos : 0 < ε) (h : 1 / p + ε ≤ μ.mass 0) :
    ∃ t ≠ 0, ε ≤ ‖μ.cex fun s => ω (t * s)‖ := by
  have inversion : (μ.mass 0 * p : ℝ) = ∑ t, μ.cex fun s => ω (t * s) := by
    rw [← cex_sum]
    simp [sum_phase, cex_eq_sum_mass]
  have total := (Complex.norm_of_nonneg (mul_nonneg (μ.mass_nonneg 0) (prime_pos (p := p)).le)).ge
  rw [inversion] at total
  by_contra! small
  have each (t : ZMod p) : ‖μ.cex fun s => ω (t * s)‖ ≤ ε + if t = 0 then 1 - ε else 0 := by
    split_ifs with zero
    exacts [by simp [zero], by simpa using (small t zero).le]
  have := total.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => each t))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this
  linarith [mul_le_mul_of_nonneg_right h (prime_pos (p := p)).le, one_div_mul_cancel (prime_pos (p := p)).ne']

/-- Conversely, a distribution with a large Fourier coefficient favours some value. -/
theorem exists_favoured_value (μ : Law (ZMod p)) : ∃ c, 1 / p + ‖μ.cex ω‖ / p ≤ μ.mass c := by
  obtain ⟨c, most⟩ := Finite.exists_max μ.mass
  have balanced : ∑ s : ZMod p, ω s = 0 := by simpa using sum_phase (1 : ZMod p)
  have shift : -μ.cex ω = ∑ s, (μ.mass c - μ.mass s : ℝ) * ω s := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, balanced, cex_eq_sum_mass, mul_zero,
      zero_sub]
  refine ⟨c, ?_⟩
  rw [← add_div, div_le_iff₀ prime_pos, ← le_sub_iff_add_le', ← norm_neg, shift]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, AddChar.norm_apply, fun s => Complex.norm_of_nonneg (sub_nonneg.2 (most s))]
  simp [mul_comm]

/-- If `F` passes the test with advantage `ε`, then the phase of some nonzero multiple of `F` has `U⁴` norm at least
`ε`. -/
theorem exists_large_norm_of_test {F : G → ZMod p} {ε : ℝ} (pos : 0 < ε)
    (h : 1 / p + ε ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, Pr[x, ∂ d (∂ c (∂ b (∂ a F))) x = 0]) :
    ∃ t ≠ 0, ε ≤ gowersNorm 4 fun x => ω (t * F x) := by
  simp only [← ex_unif_eq_expect] at h
  obtain ⟨t, ne, biased⟩ := exists_biased_phase ((unif G).bind fun a => (unif G).bind fun b => (unif G).bind fun c =>
    (unif G).bind fun d => (unif G).map (∂ d (∂ c (∂ b (∂ a F))))) pos h
  refine ⟨t, ne, biased.trans (le_of_eq_of_le ?_ (gowersNorm_pow_le (oneBounded_phase _) 4))⟩
  have scale (h : G) (P : G → ZMod p) : ∂ h (fun x => t * P x) = fun x => t * ∂ h P x :=
    funext fun _ => (mul_sub _ _ _).symm
  simp only [gowersNorm_pow, meanDerivative, Δ_phase, scale, cex_bind, cex_map, cex_unif,
    Fintype.expect_eq_sum_div_card]

/-- If the phase of `F` correlates with the phase of `P`, then `F` often agrees with `P` plus some constant. -/
theorem exists_agreement (F P : G → ZMod p) :
    ∃ c, 1 / p + (correlation (fun x => ω (F x)) fun x => ω (P x)) / p ≤ Pr[x, F x = P x + c] := by
  simpa only [correlation, cex_map, mass_map, AddChar.map_sub_eq_mul_conj, sub_eq_iff_eq_add', cex_unif,
    Fintype.expect_eq_sum_div_card] using exists_favoured_value ((unif G).map fun x => F x - P x)

end GowersFour
