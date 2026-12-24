import ShamirLeakage.Statements
import ShamirLeakage.ListRecovery.Elimination
import ShamirLeakage.ListRecovery.Pade
import ShamirLeakage.ListRecovery.RationalFunctions

/-!
# List recovery for rational functions (Proposition 11.2, proved in Section 17)

All the rational functions that hit many of the points satisfy one differential equation: `Interpolation` finds a
relation among the derivatives of numerator and denominator, and `Elimination` removes the denominator. The solutions
of the equation are described by a few parameters (`Separant`), and polynomials of low degree in these parameters tell
our functions apart (`Pade`). So there are few of them.

The case of denominator one is list recovery of Reed–Solomon codes, so the cited Theorem 10.1 is proved here too.
-/

namespace ShamirLeakage.ListRecovery

open Finset Polynomial

/-- The proposition, over any infinite field with a derivation whose characteristic is zero or exceeds `n`. -/
theorem card_le_of_many_hits {F K : Type} [Field F] [Field K] [Algebra F K] [Infinite K] (d : Derivation F K K)
    {x : K} {δ ℓ τ : ℝ} {D a b n : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hℓ : 0 < ℓ) (large : 3 ≤ δ * D)
    (larger : 2000 * ℓ / δ ^ 3 ≤ D ^ (δ / 2)) (hτ : (1 + 3 * δ) * (a + b + 2 * D) ≤ τ)
    (char : IsUnit (n.factorial : K)) (hB : 12 * D ^ 4 < n) (hab : a + b < n)
    {points : Finset (K × K)} (few : #points ≤ 2 * ℓ * τ) {𝒮 : Finset K}
    (close : ∀ φ ∈ 𝒮, ∃ g q, IsFraction d x a b φ g q ∧ τ ≤ #(hits points g q)) :
    #𝒮 ≤ 12 * D ^ 4 * (#points * ((a + b + 2) * (2 * (a + b + 1) * (12 * D ^ 4) + 1)) + 1) ^ (D + 1) := by
  have beyond : (a + b : ℝ) < τ := by
    linarith [show 0 ≤ δ * (a + b) by positivity, D.cast_nonneg (α := ℝ)]
  have char_order := char.natCast_factorial_of_le (show D + 1 ≤ n by have := Nat.le_self_pow four_ne_zero D; omega)
  obtain ⟨P, hP, degree_P, relation⟩ := exists_relation (a := a + D) (b := b + D) hδ hδ' hℓ
    (lt_of_le_of_lt (by positivity) beyond) large larger (by push_cast; linarith) few x
  obtain ⟨Q, hQ, degree_Q, equation⟩ := exists_equation char_order x hP
  have solves (φ) (hφ : φ ∈ 𝒮) : MvPolynomial.eval (fun j : Fin (D + 1) => d^[j] φ) Q = 0 := by
    obtain ⟨g, q, fraction, many⟩ := close φ hφ
    refine equation g q _ fraction.regular (fraction.pow_dvd char_order) fun u hu => relation _ _
      ((natDegree_mul_le_of_le hu fraction.num_le).trans_eq (add_comm _ _))
      ((natDegree_mul_le_of_le hu fraction.den_le).trans_eq (add_comm _ _))
      (many.trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)))
    obtain ⟨y, point, hit⟩ := mem_hits.1 hz
    exact mem_hits.2 ⟨y, point, by rw [eval_mul, eval_mul, hit, mul_left_comm]⟩
  refine (card_solutions_le (char.natCast_factorial_of_le hB.le) (n := a + b + 1) (fun 𝒯 subset parametrized => ?_)
    hQ (degree_Q.trans degree_P) solves).trans (Nat.mul_le_mul_right _ (degree_Q.trans degree_P))
  refine parametrized.card_le (x := x) (char.natCast_factorial_of_le hab) fun φ hφ => ?_
  obtain ⟨g, q, fraction, many⟩ := close φ (subset hφ)
  exact ⟨g, q, fraction, by exact_mod_cast beyond.trans_le many⟩

/-- What we use about the order `D` of the differential equation. -/
theorem order_large {δ ℓ : ℝ} {D : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hℓ : 1 ≤ ℓ)
    (hD : (2000 * ℓ / δ ^ 3) ^ (2 / δ) ≤ D) : 2000 * ℓ / δ ^ 3 ≤ D ^ (δ / 2) ∧ 3 ≤ δ * D ∧ 2 * ℓ ≤ D ∧ 3 ≤ D := by
  have pos : 0 < 2000 * ℓ / δ ^ 3 := div_pos (by linarith) (by positivity)
  have larger := Real.rpow_le_rpow (Real.rpow_nonneg pos.le _) hD (show 0 ≤ δ / 2 by positivity)
  rw [← Real.rpow_mul pos.le, show 2 / δ * (δ / 2) = 1 by field_simp, Real.rpow_one] at larger
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (Nat.cast_pos.1 ((Real.rpow_pos_of_pos pos _).trans_le hD))
  have plain := larger.trans (Real.rpow_le_rpow_of_exponent_le one (show δ / 2 ≤ 1 by linarith))
  rw [Real.rpow_one, div_le_iff₀ (by positivity)] at plain
  have := mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ.le (by linarith) three_ne_zero) D.cast_nonneg
  have := mul_le_mul_of_nonneg_left hδ' D.cast_nonneg
  exact ⟨larger, by linarith, by linarith, by exact_mod_cast (show (3 : ℝ) ≤ D by linarith)⟩

theorem bound_le_pow {D B P c n : ℕ} (hD : 3 ≤ D) (hB : B < n) (hc : c + 2 * D ≤ n) (hP : P ≤ n * D) :
    B * (P * ((c + 2) * (2 * (c + 1) * B + 1)) + 1) ^ (D + 1) ≤ n ^ (7 * D) := by
  have pos : 0 < n := by omega
  have degree : P * ((c + 2) * (2 * (c + 1) * B + 1)) < n ^ 5 :=
    calc _ < n * D * (n * (2 * n * n)) :=
          Nat.mul_lt_mul_of_le_of_lt hP (Nat.mul_lt_mul_of_le_of_lt (by omega)
            (by nlinarith [Nat.mul_le_mul_right B (show c + 1 ≤ n by omega)]) pos) (Nat.mul_pos pos (by omega))
      _ = n ^ 4 * (2 * D) := by ring
      _ ≤ n ^ 4 * n := Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ n * (n ^ 5) ^ (D + 1) := Nat.mul_le_mul hB.le (Nat.pow_le_pow_left degree _)
    _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right pos (by omega)

/-- The proposition over a prime field. All that matters about the lists is their total size. -/
theorem card_fractions_le {δ ℓ τ : ℝ} {D a b p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 3) (hℓ : 1 ≤ ℓ) (hD : (2000 * ℓ / δ ^ 3) ^ (2 / δ) ≤ D) (hB : 12 * D ^ 4 < #I) (hp : #I < p)
    (hτ : (1 + 3 * δ) * (a + b + 2 * D) ≤ τ) {S : ZMod p → Finset (ZMod p)} (short : ∑ z ∈ I, (#(S z) : ℝ) ≤ 2 * ℓ * τ)
    {Φ : Finset ((ZMod p)[X] × (ZMod p)[X])} (distinct : ∀ φ ∈ Φ, ∀ φ' ∈ Φ, φ.1 * φ'.2 = φ'.1 * φ.2 → φ = φ')
    (close : ∀ φ ∈ Φ, φ.1.natDegree ≤ a ∧ φ.2.natDegree ≤ b ∧
      τ ≤ #{z ∈ I | φ.2.eval z ≠ 0 ∧ φ.1.eval z / φ.2.eval z ∈ S z}) : #Φ ≤ #I ^ (7 * D) := by
  obtain rfl | ⟨φ₀, hφ₀⟩ := Φ.eq_empty_or_nonempty
  · exact Nat.zero_le _
  classical
  obtain ⟨larger, large, hℓD, three⟩ := order_large hδ hδ' hℓ hD
  have many (φ) (hφ : φ ∈ Φ) : a + b + 2 * D ≤ #{z ∈ I | φ.2.eval z ≠ 0 ∧ φ.1.eval z / φ.2.eval z ∈ S z} := by
    exact_mod_cast ((le_mul_of_one_le_left (by positivity) (by linarith)).trans hτ).trans (close φ hφ).2.2
  have room := (many φ₀ hφ₀).trans (card_filter_le _ _)
  have nonzero (φ) (hφ : φ ∈ Φ) : φ.2 ≠ 0 := fun zero => by
    obtain ⟨z, hz⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (many φ hφ))
    exact (mem_filter.1 hz).2.1 (by rw [zero, eval_zero])
  -- Move the lists and the functions into the field of rational functions.
  obtain ⟨d, usual⟩ := exists_derivative (F := ZMod p)
  let ι := algebraMap (ZMod p)[X] (RatFunc (ZMod p))
  have injective := RatFunc.algebraMap_injective (ZMod p)
  have := Infinite.of_injective _ injective
  have char : IsUnit ((#I).factorial : RatFunc (ZMod p)) := (IsUnit.natCast_factorial_iff_of_charP p).2 hp
  let points := I.biUnion fun z => (S z).image fun y => (RatFunc.C z, RatFunc.C y)
  have few : #points ≤ 2 * ℓ * τ := by
    rw [← Nat.cast_sum] at short
    exact (Nat.cast_le.2 (card_biUnion_le.trans (sum_le_sum fun z _ => card_image_le))).trans short
  have few' : (#points : ℝ) ≤ #I * D :=
    calc _ ≤ 2 * ℓ * #I := few.trans <|
          mul_le_mul_of_nonneg_left ((close φ₀ hφ₀).2.2.trans (Nat.cast_le.2 (card_filter_le _ _))) (by linarith)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hℓD (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  have same : #(Φ.image fun φ => ι φ.1 / ι φ.2) = #Φ := card_image_of_injOn fun φ hφ φ' hφ' h =>
    distinct φ hφ φ' hφ' <| injective <| by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero (nonzero φ hφ))
        (RatFunc.algebraMap_ne_zero (nonzero φ' hφ'))).1 h
  rw [← same]
  refine (card_le_of_many_hits d (x := RatFunc.X) (points := points) hδ hδ' (by linarith) large larger hτ char hB
    (by omega) few ?_).trans (bound_le_pow three hB room (by exact_mod_cast few'))
  refine forall_mem_image.2 fun φ hφ => ?_
  obtain ⟨hg, hq, agrees⟩ := close φ hφ
  obtain ⟨g, q, fraction, values⟩ := exists_isFraction usual (nonzero φ hφ) hg hq
  refine ⟨g, q, fraction, agrees.trans (Nat.cast_le.2 (card_le_card_of_injOn RatFunc.C (fun z hz => ?_)
    RatFunc.C_injective.injOn))⟩
  obtain ⟨hz, regular, listed⟩ := mem_filter.1 hz
  exact mem_hits.2 ⟨_, mem_biUnion.2 ⟨z, hz, mem_image_of_mem _ listed⟩, values z regular⟩

end ListRecovery

open Filter Finset Polynomial ListRecovery

/-- **Proposition 11.2.** Few rational functions of low degree take values in given short lists at many points. -/
theorem list_recovery : ListRecovery := by
  intro δ ℓ τ D a b p _ I hδ hδ' hℓ hD hB hp half hτ S short Φ
  refine card_fractions_le hδ hδ' hℓ (hD ▸ Nat.le_ceil _) hB hp hτ
    ((sum_le_card_nsmul _ _ ℓ fun z _ => short z).trans ?_)
  rw [nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left half (zero_le_one.trans hℓ)]

/-- **Theorem 10.1.** Reed–Solomon codes over prime fields are list recoverable at every constant rate. -/
theorem reed_solomon_list_recovery : ReedSolomonListRecovery := by
  intro ρ ρ' ℓ pos lt
  obtain ⟨δ, hδ, hδ', gap⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 3 ∧ 0 < ρ' - (1 + 3 * δ) * ρ := by
    obtain ⟨δ, hδ, small⟩ := _root_.exists_between (lt_min one_pos (div_pos (sub_pos.2 lt) pos))
    rw [lt_min_iff, lt_div_iff₀ pos] at small
    exact ⟨δ / 3, by linarith, by linarith [small.1], by linarith [small.2]⟩
  obtain ⟨ℓ', hℓ', enough⟩ : ∃ ℓ' : ℝ, 1 ≤ ℓ' ∧ ℓ ≤ ℓ' * (2 * ρ') :=
    ⟨max 1 (ℓ / (2 * ρ')), le_max_left _ _, (div_le_iff₀ (by linarith)).1 (le_max_right _ _)⟩
  obtain ⟨D, hD⟩ := exists_nat_ge ((2000 * ℓ' / δ ^ 3) ^ (2 / δ))
  refine ⟨7 * D, ?_⟩
  filter_upwards [eventually_gt_atTop (12 * D ^ 4),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 + 3 * δ) * (2 * D) / (ρ' - (1 + 3 * δ) * ρ))]
  rintro _ hB large p _ I rfl hp S short Φ close
  rw [← card_image_of_injective (f := fun g => (g, (1 : (ZMod p)[X]))) Φ fun _ _ => congrArg Prod.fst]
  refine card_fractions_le (τ := ρ' * #I) (a := ⌊ρ * #I⌋₊) (b := 0) (S := S) hδ hδ' hℓ' hD hB hp ?degrees ?short
    ?distinct ?close
  case degrees =>
    have floor := Nat.floor_le (mul_nonneg pos.le (#I).cast_nonneg)
    rw [Nat.cast_zero]
    linarith [(div_le_iff₀ gap).1 large, mul_le_mul_of_nonneg_left floor hδ.le]
  case short =>
    refine (sum_le_card_nsmul _ _ _ fun z _ => (Nat.cast_le.2 (short z)).trans enough).trans_eq ?_
    rw [nsmul_eq_mul]
    ring
  case distinct =>
    simp only [forall_mem_image, mul_one]
    exact fun g _ g' _ same => by rw [same]
  case close =>
    exact forall_mem_image.2 fun g hg => ⟨Nat.le_floor (close g hg).1, natDegree_one.le, by simpa using (close g hg).2⟩

end ShamirLeakage
