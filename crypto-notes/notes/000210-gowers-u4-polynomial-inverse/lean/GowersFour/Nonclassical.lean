import GowersFour.InverseU4
import GowersFour.Converse
import GowersFour.CubicTest
/-!
# Non-classical cubics are needed when `p = 2`

The introduction cites the fact that Theorem 1.1(a) is false for `p = 2`, whatever the bound. We prove it with the phase of
`|x| / 8`, where `|x|` is the number of ones. Its third derivative is `∑ aᵢ bᵢ cᵢ`. If it correlated with an ordinary cubic,
the two third derivatives would agree on a large subspace (Proposition 9.1). But that of an ordinary cubic vanishes when
`a = b`, so the subspace would be orthogonal to itself, and could not be large. One binary digit of `|x|` shows in the
same way that Corollary 1.2 is false for `p = 2`.
-/

noncomputable section

open BigOperators Finset ComplexConjugate

namespace GowersFour

variable {p n : ℕ} [Fact p.Prime]

/-- The number of ones modulo 8. -/
def weight (x : Fin n → ZMod 2) : ZMod 8 := (∑ i, (x i).val : ℕ)

theorem third_derivative_weight (a b c x : Fin n → ZMod 2) :
    ∂ c (∂ b (∂ a weight)) x = embed (∑ i, a i * (b i * c i)) := by
  simp only [fwdDiff, weight, Nat.cast_sum, ← sum_sub_distrib, map_sum]
  exact sum_congr rfl fun i _ => third_derivative_val (a i) (b i) (c i) (x i)

theorem annihilated_weight : Annihilated 4 (weight (n := n)) := fun a b c d x => by
  rw [fwdDiff, third_derivative_weight, third_derivative_weight, sub_self]

/-- The number of ones divided by 8 is a non-classical cubic. -/
theorem weight_div_eight : IsNonclassicalCubic fun x : Fin n → ZMod 2 => ((∑ i, (x i).val : ℕ) / (8 : ℕ) : ℝ) := by
  simp only [← ZMod.toAddCircle_natCast]
  exact annihilated_weight.comp ZMod.toAddCircle

/-- The third derivative of an ordinary cubic is a trilinear form. -/
theorem exists_third_derivative {P : (Fin n → ZMod p) → ZMod p} (h : HasDegreeLE P 3) :
    ∃ T : TrilinearForm p (Fin n → ZMod p), ∀ a b c x, ∂ c (∂ b (∂ a P)) x = T a b c := by
  choose B hessian using fun a => exists_hessian (Q := ∂ a P) (h.difference a)
  have symm (a b c) : B a b c = B b a c := by
    simp only [← hessian _ _ c 0, fwdDiff, add_right_comm _ a b]
    ring
  refine ⟨linearOfAdd B fun a a' => LinearMap.ext₂ fun b c => ?_, hessian⟩
  simp only [LinearMap.add_apply, symm _ b c, map_add]

/-- If the third derivative of `g` is the phase of `T`, then a large mean of `g` forces `T` to have small analytic rank. -/
theorem mean_cubic_phase {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] {g : G → ℂ} {T : TrilinearForm p G}
    (derivative : ∀ a b c x, Δ c (Δ b (Δ a g)) x = ω (T a b c)) : ‖𝔼 x, g x‖ ^ 8 ≤ 𝔼 a, Pr[b, T a b = 0] := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mean_le_gowersNorm 3 g) 8).trans ((gowersNorm_pow 3 g).trans_le ?_)
  simp only [meanDerivative, derivative, Fintype.expect_const, pr_apply_eq_zero]
  exact (RCLike.norm_expect_le (K := ℂ)).trans <| expect_le_expect fun a _ =>
    (RCLike.norm_expect_le (K := ℂ)).trans (mean_linear_phases fun b c x => by simp [fwdDiff])

/-- A phase with the third derivative of `|x| / 8` has correlation at most `2 ^ (-n/48)` with any ordinary cubic. -/
theorem correlation_of_third_derivative {W : (Fin n → ZMod 2) → ZMod 8}
    (third : ∀ a b c x, ∂ c (∂ b (∂ a W)) x = embed (∑ i, a i * (b i * c i))) {P : (Fin n → ZMod 2) → ZMod 2}
    (cubic : HasDegreeLE P 3) {r : ℝ} (h : Large 2 r (correlation (fun x => ω (W x)) fun x => ω (P x))) : n ≤ 48 * r := by
  obtain ⟨S, derivative⟩ := exists_third_derivative cubic
  have diagonal (a b) : S a a b = 0 := by
    simp only [← derivative a a b 0, fwdDiff, add_assoc _ a a, ZModModule.add_self, add_zero]
    grind
  obtain ⟨T, value⟩ : ∃ T : TrilinearForm 2 (Fin n → ZMod 2), ∀ a b c, T a b c = ∑ i, a i * (b i * c i) - S a b c :=
    ⟨∑ i, cube (.proj i) + S, by simp [cube_apply, CharTwo.sub_eq_add]⟩
  obtain ⟨V, big, vanish⟩ := exists_vanishing_subspace T <| (h.pow 8).trans <| mean_cubic_phase fun a b c x => by
    simp only [Δ_mul_conj, Δ_phase, third, derivative, phase_embed, value, AddChar.map_sub_eq_mul_conj]
  have self : V ≤ V.perp := fun b hb => Submodule.mem_perp.2 fun a ha => by
    have idempotent : ∀ s t : ZMod 2, s * (s * t) = s * t := by decide
    simpa only [value, diagonal, sub_zero, dotProduct, idempotent] using vanish a ha a ha b hb
  have half := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_add_finrank_le_of_le_perp self)
  push_cast [codim, dim, Module.finrank_fin_fun, Fintype.card_fin] at half big
  linarith

/-- The correlation of the phase of `|x| / 8` with any ordinary cubic is at most `2 ^ (-n/48)`. -/
theorem correlation_weight {P : (Fin n → ZMod 2) → ZMod 2} (cubic : HasDegreeLE P 3) {r : ℝ}
    (h : Large 2 r (correlation (fun x => ω (weight x)) fun x => ω (P x))) : n ≤ 48 * r :=
  correlation_of_third_derivative third_derivative_weight cubic h

/-- For `p = 2`, a bounded function of norm 1 can have arbitrarily small correlation with every ordinary cubic. -/
theorem classical_cubics_fail {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (f : (Fin n → ZMod 2) → ℂ), OneBounded f ∧ gowersNorm 4 f = 1 ∧
      ∀ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 3 → (correlation f fun x => ω (P.eval x)) < c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (48 * -Real.logb 2 c)
  refine ⟨n, _, oneBounded_phase weight, (annihilated_weight.comp ZMod.toAddCircle).gowersNorm_eq_one,
    fun P cubic => not_le.1 fun le => hn.not_ge (correlation_weight ⟨P, cubic, fun _ => rfl⟩ ?_)⟩
  rwa [Large, neg_neg, Nat.cast_ofNat, Real.rpow_logb two_pos one_lt_two.ne' hc]

/-! ## The test for `p = 2` -/

/-- The density of the zeros of a function into `𝔽₂` is read off from the mean of its phase. -/
theorem dens_zero_two {G : Type} [Fintype G] [Nonempty G] (S : G → ZMod 2) :
    ((dens {x | S x = 0} : ℝ) : ℂ) = (1 + 𝔼 x, ω (S x)) / 2 := by
  have each (t : ZMod 2) : ((if t = 0 then 1 else 0 : ℝ) : ℂ) = (1 + ω t) / 2 := by
    have := sum_phase t
    have two : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [two, sum_pair zero_ne_one, zero_mul, one_mul, AddChar.map_zero_eq_one] at this
    rw [this]
    split_ifs <;> simp
  rw [dens_eq_pr, pr_eq_expect, Complex.ofReal_expect]
  simp only [each, ← expect_div, expect_add_distrib, Fintype.expect_const]

/-- The leading binary digit of a number modulo 8. -/
def top (w : ZMod 8) : ZMod 2 := (w.val / 4 : ℕ)

/-- The phase of this digit changes sign when 4 is added, so only odd frequencies occur in it. -/
theorem exists_expansion_top : ∃ c : ZMod 8 → ℂ, OneBounded c ∧ (∀ k, 4 * k = 0 → c k = 0) ∧
    ∀ w, ω (top w) = ∑ k, c k * ω (k * w) := by
  have bounded (k : ZMod 8) := (oneBounded_phase top).mul (oneBounded_phase (-(k * ·)))
  refine ⟨fun k => 𝔼 s, ω (top s) * ω (-(k * s)), fun k => (bounded k).norm_mean_le, fun k even => ?_, fun w => ?_⟩
  · have flip : ∀ s, top (s + 4) = top s + 1 := by decide
    have minus : ω (1 : ZMod 2) = -1 := by
      have := sum_phase (1 : ZMod 2)
      have two : (univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [two, sum_pair zero_ne_one, zero_mul, one_mul, AddChar.map_zero_eq_one, ite_eq_right one_ne_zero] at this
      linear_combination this
    have shift := mean_add_right 4 fun s : ZMod 8 => ω (top s) * ω (-(k * s))
    simp only [flip, mul_add, mul_comm k 4, even, add_zero, AddChar.map_add_eq_mul, minus, mul_neg_one, neg_mul,
      expect_neg_distrib] at shift
    linear_combination -shift / 2
  · have orthogonal (s : ZMod 8) : ∑ k, ω (top s) * ω (-(k * s)) * ω (k * w) = if w = s then 8 * ω (top w) else 0 := by
      simp only [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub, ← mul_sub, ← mul_sum,
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 8), sub_eq_zero]
      split_ifs with same <;> simp [same, mul_comm]
    simp only [expect_mul, ← expect_sum_comm, orthogonal]
    rw [Fintype.expect_eq_sum_div_card]
    simp

theorem correlation_top_le (g : (Fin n → ZMod 2) → ℂ) {t : ℝ}
    (h : ∀ k : ZMod 8, 4 * k ≠ 0 → correlation (fun x => ω (k * weight x)) g ≤ t) (ht : 0 ≤ t) :
    correlation (fun x => ω (top (weight x))) g ≤ 8 * t := by
  obtain ⟨c, bounded, even, expand⟩ := exists_expansion_top
  simp only [correlation, expand, sum_mul, mul_assoc, expect_sum_comm, ← mul_expect]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ t fun k _ => ?_).trans_eq (by simp))
  by_cases zero : 4 * k = 0
  · simpa [even k zero]
  · exact (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (bounded k)).trans (h k zero))

/-- Corollary 1.2 is false for `p = 2`. The binary digit of 4 in the number of ones passes the test with a fixed advantage,
and its advantage in agreeing with an ordinary cubic is arbitrarily small. -/
theorem cubicTest_fails_two {c : ℝ} (hc : 0 < c) : ∃ (n : ℕ) (F : (Fin n → ZMod 2) → ZMod 2),
    1 / 2 + 1 / 2 ^ 49 ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, (dens {x | ∂ d (∂ c (∂ b (∂ a F))) x = 0} : ℝ) ∧
      ∀ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 3 → (dens {x | F x = P.eval x} : ℝ) < 1 / 2 + c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (48 * -Real.logb 2 (c / 8))
  have third (k : ZMod 8) (a b c x : Fin n → ZMod 2) :
      ∂ c (∂ b (∂ a fun x => k * weight x)) x = k * embed (∑ i, a i * (b i * c i)) := by
    simp only [← third_derivative_weight a b c x, fwdDiff, mul_sub]
  refine ⟨n, fun x => top (weight x), ?_, fun P cubic => ?_⟩
  · have large := correlation_top_le (n := n) (fun x => ω (top (weight x)))
      (t := gowersNorm 4 fun x => ω (top (weight x))) (fun k _ => by
        have : Annihilated 4 fun x : Fin n → ZMod 2 => k * weight x := fun a b c d x => by
          rw [fwdDiff, third, third, sub_self]
        refine le_of_eq_of_le ?_ ((this.comp ZMod.toAddCircle).correlation_le _)
        rw [correlation, ← Complex.norm_conj, map_expect (starRingEnd ℂ)]
        simp only [map_mul, Complex.conj_conj, mul_comm]
        rfl) (gowersNorm_nonneg _ _)
    have rate : 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, (dens {x | ∂ d (∂ c (∂ b (∂ a fun x : Fin n → ZMod 2 => top (weight x)))) x = 0} : ℝ) =
        (1 + gowersNorm 4 (fun x : Fin n → ZMod 2 => ω (top (weight x))) ^ 16) / 2 := by
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_div, Complex.ofReal_add, gowersNorm_four]
      simp only [Complex.ofReal_expect, dens_zero_two, Δ_phase, ← expect_div, expect_add_distrib, Fintype.expect_const,
        Complex.ofReal_one, Complex.ofReal_ofNat]
    simp only [correlation, Complex.mul_conj', AddChar.norm_apply, Complex.ofReal_one, one_pow, Fintype.expect_const,
      norm_one] at large
    have := pow_le_pow_left₀ (by norm_num) ((div_le_iff₀' (by norm_num)).2 large) 16
    rw [rate]
    linarith
  · have small := correlation_top_le (fun x => ω (P.eval x)) (t := c / 8) (fun k odd => by
      have fix : ∀ (k : ZMod 8) (t : ZMod 2), 4 * k ≠ 0 → k * embed t = embed t := by decide
      refine (not_le.1 fun le => hn.not_ge (correlation_of_third_derivative (fun a b c x => by rw [third, fix k _ odd])
        ⟨P, cubic, fun _ => rfl⟩ ?_)).le
      rwa [Large, neg_neg, Nat.cast_ofNat, Real.rpow_logb two_pos one_lt_two.ne' (by positivity)]) (by positivity)
    have agree := congrArg Complex.re (dens_zero_two fun x => top (weight x) - P.eval x)
    simp only [sub_eq_zero, AddChar.map_sub_eq_mul_conj, Complex.ofReal_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.one_re] at agree
    have := (Complex.re_le_norm _).trans small
    linarith

end GowersFour
