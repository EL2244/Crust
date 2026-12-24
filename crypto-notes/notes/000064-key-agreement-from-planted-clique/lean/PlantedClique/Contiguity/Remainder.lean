import PlantedClique.Contiguity.Fourier

/-!
# On a faint law, only low degrees matter (Lemma 10.6)

A part of constant degree is a sum of polynomially many parities, whose coefficients a circuit can store. So, after
division by a polynomial, the remainder of a test is a test. On a faint law it is therefore about as small as Parseval's
identity makes it on uniform signs.

The paper states the lemma for contiguous laws, where the degree has to be large enough to pay for the factor `m ^ c₁`
of Definition 10.5. We first weaken such a law until it is faint, and then there is nothing to pay.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cube Finset

variable {I : Type} [Fintype I] {f : (I → Bool) → ℝ} {Z j D : ℕ} {θ : ℝ}

/-! ## On uniform signs -/

/-- The remainder has the Fourier coefficients of `U_θ f` above the degree `D`, and no others. -/
theorem coeff_remainder (D : ℕ) (θ : ℝ) (f : (I → Bool) → ℝ) (S : Finset I) :
    coeff (remainder D θ f) S = if #S ≤ D then 0 else θ ^ #S * coeff f S := by
  classical
  unfold remainder level
  rw [coeff_sub, coeff_sum]
  simp only [coeff_const_mul, coeff_noiseOp, coeff_part, mem_powersetCard, subset_univ, true_and, mul_ite, mul_zero,
    sum_ite_eq, mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp

/-- **Equation (8.2), second half.** On uniform signs the remainder is small, by Parseval's identity. -/
theorem normSq_remainder_le (bounded : ∀ y, |f y| ≤ 1) (hθ : |θ| ≤ 1) (D : ℕ) :
    normSq (remainder D θ f) ≤ (|θ| ^ (D + 1)) ^ 2 := by
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) (sum_coeff_sq_le_one bounded univ))
  rw [normSq, ← parseval, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [coeff_remainder]
  split_ifs with low
  · rw [zero_pow two_ne_zero]; positivity
  · rw [mul_pow, ← sq_abs (θ ^ _), abs_pow]
    gcongr ?_ ^ 2 * _
    exact pow_le_pow_of_le_one (abs_nonneg θ) hθ (by omega)

/-! ## The parts of low degree are easy to compute -/

/-- There are polynomially many parities of each low degree. -/
private theorem card_level_le (pos : 0 < Z) (few : Fintype.card I ≤ Z) (low : j ≤ D) :
    #(powersetCard j (univ : Finset I)) ≤ Z ^ D := by
  grw [card_powersetCard, card_univ, Nat.choose_le_pow, few, Nat.pow_le_pow_right pos low]

/-- Each has a coefficient of at most 1, so their sum is polynomially bounded. -/
private theorem abs_level_le (pos : 0 < Z) (few : Fintype.card I ≤ Z) (low : j ≤ D) (bounded : ∀ y, |f y| ≤ 1)
    (y : I → Bool) : |level j f y| ≤ (Z : ℝ) ^ D := by
  have term (S : Finset I) : |coeff f S * chi S y| ≤ 1 := by
    grw [abs_mul, abs_chi, mul_one, abs_coeff_le, Law.ex_le_const _ bounded]
  grw [level, part, abs_sum_le_sum_abs, term, sum_const, nsmul_one, card_level_le pos few low, Nat.cast_pow]

/-- A part of constant degree is a multiple of a test, even if `f` itself is hard to compute. -/
theorem tossable_level (D : ℕ) : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (f : (I → Bool) → ℝ), 2 ≤ Z →
    Fintype.card I ≤ Z → (∀ y, |f y| ≤ 1) → ∀ j ≤ D, Tossable (Z ^ K) fun y => level j f y / (Z : ℝ) ^ D := by
  apply Exists.intro
  intro I _ Z f hZ few bounded j low
  have sets := (Fintype.card_coe _).trans_le (card_level_le (by omega) few low)
  have parities (y : I → Bool) :
      level j f y = ∑ S : powersetCard j (univ : Finset I), coeff f S * ∏ i ∈ S.1, sgn (!y i) :=
    (sum_coe_sort _ _).symm.trans <| sum_congr rfl fun S _ =>
      congrArg _ (prod_congr rfl fun i _ => by cases y i <;> simp)
  apply Tossable.mono
  · apply EasyReal.tossable
    · simp only [parities]
      easy_rules
    · intro y
      rw [abs_div, abs_pow, Nat.abs_cast]
      exact div_le_one_of_le₀ (abs_level_le (by omega) few low bounded y) (by positivity)
  · poly_size

/-- To toss the remainder, toss either `U_θ f` or one of the parts that are subtracted from it. -/
theorem tossable_remainder (D : ℕ) : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (f : (I → Bool) → ℝ) (θ : ℝ), 2 ≤ Z →
    Fintype.card I ≤ Z → Tossable Z f → |θ| ≤ 1 →
      Tossable (Z ^ K) fun y => remainder D θ f y / (2 * (D + 1) * Z ^ D : ℕ) := by
  obtain ⟨K, parts⟩ := tossable_level D
  apply Exists.intro
  intro I _ Z f θ hZ few test hθ
  have pos : 0 < Z := by omega
  have scale : (1 : ℝ) ≤ (D + 1) * Z ^ D := by exact_mod_cast Nat.mul_pos D.succ_pos (Nat.pow_pos pos)
  have noisy : Tossable (4 * Z + 2 + 1) fun y => ((D + 1) * Z ^ D : ℝ)⁻¹ * noiseOp θ f y :=
    (tossable_noiseOp test hθ).const_mul (by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ scale)
  have low : Tossable (Z ^ K + 1) fun y => (unif (Fin (D + 1))).ex fun j => -θ ^ j.val * (level j f y / Z ^ D) :=
    .mix _ fun j => (parts I Z f hZ few test.bounded j j.is_le).const_mul
      (by rw [abs_neg, abs_pow]; exact pow_le_one₀ (abs_nonneg θ) hθ)
  -- The function that we want is the average of these two.
  apply Tossable.mono
  · refine ((noisy.mono (Nat.le_add_right _ _)).midpoint (low.mono (Nat.le_add_left _ _))).congr fun y => ?_
    simp only [remainder, sum_range, ex_unif, Fintype.card_fin, neg_mul, sum_neg_distrib, ← mul_div_assoc, ← sum_div]
    push_cast
    field_simp
    ring
  · poly_size

/-! ## On a faint law -/

/-- Faintness extends to a function that is `B` times a test. Only the additive error grows. -/
theorem Faint.multiple {P : Law (I → Bool)} (faint : Faint Z P) {B : ℝ} (pos : 0 < B)
    (test : Tossable Z fun y => f y / B) : (P.ex fun y => |f y|) ≤ 3 * √(normSq f) + B / Z := by
  have norm : √(normSq fun y => f y / B) = √(normSq f) / B := by
    simp only [normSq, div_pow, Law.ex_div_const]
    rw [Real.sqrt_div' _ (sq_nonneg B), Real.sqrt_sq pos.le]
  calc (P.ex fun y => |f y|) = B * P.ex fun y => |f y / B| := by
        simp only [abs_div, abs_of_pos pos, Law.ex_div_const, mul_div_cancel₀ _ pos.ne']
    _ ≤ B * (3 * (√(normSq f) / B) + 1 / Z) := by grw [faint _ test, norm]
    _ = 3 * √(normSq f) + B / Z := by field_simp

/-- **Lemma 10.6,** for faint laws. The remainder of a test is about as small on them as on uniform signs. -/
theorem faint_remainder (D : ℕ) : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (P : Law (I → Bool)) (f : (I → Bool) → ℝ),
    2 ≤ Z → Fintype.card I ≤ Z → Faint (Z ^ K) P → Tossable Z f → ∀ θ : ℝ, |θ| ≤ 1 →
      (P.ex fun y => |remainder D θ f y|) ≤ 3 * |θ| ^ (D + 1) + 1 / Z := by
  obtain ⟨K, tossable⟩ := tossable_remainder D
  obtain ⟨K', large⟩ : ∃ K', ∀ Z, 2 ≤ Z → Z ^ K + 2 * (D + 1) * Z ^ D * Z ≤ Z ^ K' := by
    apply Exists.intro
    intro Z hZ
    poly_size
  refine ⟨K', fun I _ Z P f hZ few faint test θ hθ => ?_⟩
  have pos : 0 < Z := by omega
  specialize large Z hZ
  have onNoise : √(normSq (remainder D θ f)) ≤ |θ| ^ (D + 1) :=
    Real.sqrt_le_iff.2 ⟨by positivity, normSq_remainder_le test.bounded hθ D⟩
  have error : ((2 * (D + 1) * Z ^ D : ℕ) / (Z ^ K' : ℕ) : ℝ) ≤ 1 / Z := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Nat.cast_mul]
    exact Nat.cast_le.2 (by omega)
  linarith [faint.multiple (by positivity) ((tossable I Z f θ hZ few test hθ).mono (by omega))]

end PlantedClique
