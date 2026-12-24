import Mathlib
import CosetGaussianTheta
/-! Lemma B5 at ℓ = 163, with the ideal distribution of Section B.2 and the constants evaluated. -/
open NumberField InfinitePlace Finset MeasureTheory RingHeights Polynomial LatticeThetaSums Real
namespace RingViewTails
variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {163} ℚ K]
instance : Fact (Nat.Prime 163) := ⟨by norm_num⟩
instance : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex (n := 163) K (by norm_num)
lemma tot : Nat.totient 163 = 162 := Nat.totient_prime Fact.out
lemma places : Fintype.card (InfinitePlace K) = 81 := by
  have a := IsTotallyComplex.finrank K
  have b := card_add_two_mul_card_eq_rank K
  have c := IsCyclotomicExtension.Rat.finrank 163 K
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces]; rw [tot] at c; omega
lemma disc : |(discr K : ℝ)| = 163 ^ 161 := by
  rw [IsCyclotomicExtension.Rat.discr_prime 163 K]; norm_num
/-- The number 2 stays prime, and its residue field has 2^162 elements. -/
theorem residue_field : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (red : 𝓞 K →+* F),
    (∀ x, red x = 0 ↔ 2 ∣ x) ∧ Function.Surjective red ∧ Fintype.card F = 2 ^ 162 := by
  haveI : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hP, lo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {((2 : ℕ) : ℤ)})
  have o : orderOf ((2 : ℕ) : ZMod 163) = 162 := orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide +kernel) fun p hp d => by
    have : p = 2 ∨ p = 3 := by
      have : p ∣ 2 * 3 ^ 4 := d
      rcases (Nat.Prime.dvd_mul hp).1 this with h | h
      exacts [.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h),
        .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))]
    rcases this with rfl | rfl <;> decide +kernel
  have nP : Ideal.absNorm P = 2 ^ 162 := by
    rw [Ideal.absNorm_eq_pow_inertiaDeg' P Nat.prime_two, Ideal.inertiaDeg'_eq_inertiaDeg,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 163) 2 K P (by norm_num), o]
  have n2 : Ideal.absNorm (Ideal.span {((2 : ℕ) : 𝓞 K)}) = 2 ^ 162 := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank 163 K, tot]
  have le : Ideal.span {((2 : ℕ) : 𝓞 K)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa using (Ideal.mem_of_liesOver P (Ideal.span {((2 : ℕ) : ℤ)}) 2).1 (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 le
  have e : P = Ideal.span {(2 : 𝓞 K)} := by
    rw [hQ, map_mul, nP] at n2
    rw [Ideal.absNorm_eq_one_iff.1 (by simpa using n2 : Ideal.absNorm Q = 1), Ideal.mul_top] at hQ
    simpa using hQ.symm
  haveI : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).1 (by rw [nP]; norm_num)
  refine ⟨𝓞 K ⧸ P, Ideal.Quotient.field P, Fintype.ofFinite _, Ideal.Quotient.mk P, fun x => ?_, Ideal.Quotient.mk_surjective, ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem, e, Ideal.mem_span_singleton]
  · rw [← nP]; exact (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _)).symm

/-- weight exp(-π|χ|²/s²) with s² = e = 162 -/
noncomputable def κ₀ : ℝ := 2 * π / ((162 : ℕ) * (√162) ^ 2)
noncomputable def β₀ : ℝ := exp (-π * (1 - 0.64) * ((162 : ℕ) * (1 / 4))) / √(0.64 ^ 162)
lemma κ₀_pos : 0 < κ₀ := by unfold κ₀; positivity
lemma β₀_le : β₀ ≤ 1 / 10000 := by
  have s : √((0.64 : ℝ) ^ 162) = 0.8 ^ 162 := by
    rw [show (0.64 : ℝ) ^ 162 = (0.8 ^ 162) ^ 2 by norm_num, sqrt_sq (by positivity)]
  have : exp (-π * (1 - 0.64) * ((162 : ℕ) * (1 / 4))) ≤ exp (-1) ^ 45 * exp (-0.8) := by
    rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.2; push_cast; nlinarith [pi_gt_d4]
  have a : exp (-0.8 : ℝ) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (x := 0.8) (by norm_num); linarith
  rw [β₀, s, div_le_iff₀ (by positivity)]
  calc _ ≤ (0.36788 : ℝ) ^ 45 * (1 / 2) := this.trans (by gcongr; linarith [exp_neg_one_lt_d9])
    _ ≤ _ := by norm_num
lemma wide : Wide K κ₀ (2 ^ 162 - 1) β₀ :=
  wide_of 162 (by rw [places]) (by rw [disc]; norm_num) (√162) _ (1 / 4) 0.64 (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by rw [sq_sqrt (by norm_num)]; norm_num)
variable {K}
lemma mass (z : InfinitePlace K → ℂ) : ∑' c, gw κ₀ z c ≠ 0 ∧ ∑' c, gw κ₀ z c ≠ ⊤ := by
  have b := β₀_le
  refine ⟨((ENNReal.ofReal_pos.2 (div_pos ?_ (vol_pos _ κ₀_pos))).trans_le
    (normaliser κ₀ _ β₀ κ₀_pos (by norm_num) (by linarith) (wide K) z)).ne', ?_⟩
  · rw [sub_pos, div_lt_one (by linarith)]; linarith
  · obtain ⟨S, h, -⟩ := coset_mass_bound κ₀ _ β₀ κ₀_pos (by norm_num) (by linarith) (wide K) ⊤ top_ne_bot 1 (fun _ => one_pos) z
    simp only [Submodule.mem_top, if_true, Pi.one_apply, one_mul] at h
    unfold gw; rw [h]; exact ENNReal.ofReal_ne_top
instance : MeasurableSpace (𝓞 K) := ⊤
instance : DiscreteMeasurableSpace (𝓞 K) := ⟨fun _ => trivial⟩
instance : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
/-- the law of d, where χ = l/2 + d has the ideal distribution -/
noncomputable def ideal (l : 𝓞 K) : Measure (𝓞 K) :=
  (PMF.normalize (gw κ₀ fun w => w.embedding (l : K) / 2) (mass _).1 (mass _).2).toMeasure
instance (l : 𝓞 K) : IsProbabilityMeasure (ideal l) := PMF.toMeasure.isProbabilityMeasure _

set_option exponentiation.threshold 300 in
/-- **Lemma B5 at ℓ = 163.** The challenge is (x, d) with x uniform and c_i = l_i(x) + 2 d_i. P is a set of challenges that pass the
tests on x and on op(χ_i), and at which both responses v and v'' have the congruence and the size bound of Lemma B2(c). -/
theorem ring_half {F : Type} [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (red : 𝓞 K →+* F) (ker : ∀ x, red x = 0 ↔ 2 ∣ x) (hF : Fintype.card F = 2 ^ 162)
    (Z : F[X]) (k' : ℕ) (hk : k' < Z.natDegree) (h7 : 7 ≤ Z.natDegree) (hk' : k' ≤ 140)
    (q : ℕ) (Ω τ₀ : ℝ) (Ω0 : 0 < Ω) (hτ : τ₀ = 3.6 * 162 / √(2 * π)) (hq : 8 * τ₀ * Ω < q)
    (l c'' : F → Fin (k'+1) → 𝓞 K) (hl : ∀ x i, Z.eval x ≠ 0 → red (l x i) = x ^ i.val / Z.eval x)
    (hc : ∀ x i, rms (c'' x i) ^ 2 ≤ 163 ^ 2 / (2 * 162))
    (φ0 φ0'' : 𝓞 K) (φ : Fin (k'+1) → 𝓞 K) (P : F × (Fin (k'+1) → 𝓞 K) → Prop) (v v'' : F × (Fin (k'+1) → 𝓞 K) → 𝓞 K)
    (hP : ∀ ω, P ω → Z.eval ω.1 ≠ 0 ∧ (∀ i (w : InfinitePlace K), w ((l ω.1 i + 2 * ω.2 i : 𝓞 K) : K) ≤ 2 * τ₀) ∧
      rms (v ω) ≤ Ω ∧ rms (v'' ω) ≤ Ω ∧
      (q : 𝓞 K) ∣ v ω - (φ0 + ∑ i, (l ω.1 i + 2 * ω.2 i) * φ i) ∧ (q : 𝓞 K) ∣ v'' ω - (φ0'' + ∑ i, c'' ω.1 i * φ i))
    (μ : Measure (F × (Fin (k'+1) → 𝓞 K)))
    (hμ : μ = ∑ x, (2 ^ 162 : ENNReal)⁻¹ • (Measure.pi fun i => ideal (l x i)).map (Prod.mk x)) :
    μ {ω | P ω} ≤ 4 * Z.natDegree * (2 ^ 162)⁻¹ + (2 ^ 175)⁻¹ ∨ ∃ (u : Fin (k'+1) → F) (y y'' : F),
      μ {ω | P ω ∧ ¬ (red (v ω) = y + ∑ i, u i * (ω.1 ^ i.val / Z.eval ω.1) ∧
        red (v'' ω) = y'' + ∑ i, u i * red (c'' ω.1 i))} ≤ (2 ^ 175)⁻¹ := by
  classical
  have b := β₀_le
  have b0 : 0 ≤ β₀ := by unfold β₀; positivity
  have s2 : √162 ^ 2 = (162 : ℝ) := sq_sqrt (by norm_num)
  have s0 : (12.7 : ℝ) ≤ √162 := le_sqrt_of_sq_le (by norm_num)
  have T : 232 ≤ τ₀ := by
    rw [hτ, le_div_iff₀ (by positivity)]
    have : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
    linarith
  have sd : √|(discr K : ℝ)| ≤ 162 ^ 81 := by rw [disc]; exact sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have v0 := vol_pos (K := K) κ₀ κ₀_pos
  have v1 : vol K κ₀ ≤ 1 / 162 ^ 81 := by
    have : κ₀ / (2 * π) = 1 / 162 ^ 2 := by rw [κ₀, s2]; field_simp; norm_num
    rw [vol, places, this]
    calc _ ≤ (1 / 162 ^ 2 : ℝ) ^ 81 * 162 ^ 81 := by gcongr
      _ = _ := by norm_num
  have bb : β₀ / (1 - β₀) ≤ 1 / 9999 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q0 : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hq
  have pi' : κ₀ * ((Fintype.card (InfinitePlace K) : ℝ) * Ω ^ 2) / (Ω / √162) ^ 2 = π := by
    rw [places, κ₀, div_pow, s2]; field_simp; norm_num
  have ra : (1 / (1 - β₀) / vol K κ₀ / ((1 - β₀ / (1 - β₀)) / vol K κ₀)) ^ (k' + 1) ≤ 1.03 := by
    have e : 1 / (1 - β₀) / vol K κ₀ / ((1 - β₀ / (1 - β₀)) / vol K κ₀) = 1 / (1 - 2 * β₀) := by
      have : 1 - β₀ ≠ 0 := by linarith
      rw [div_div_div_cancel_right₀ v0.ne', one_sub_div this, div_div_div_cancel_right₀ this]; ring
    have u : 1 / (1 - 2 * β₀) ≤ 5000 / 4999 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [e]
    calc _ ≤ (5000 / 4999 : ℝ) ^ (k' + 1) := pow_le_pow_left₀ (div_nonneg one_pos.le (by linarith)) u _
      _ ≤ (5000 / 4999 : ℝ) ^ 141 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  have r0 : 0 ≤ (1 / (1 - β₀) / vol K κ₀ / ((1 - β₀ / (1 - β₀)) / vol K κ₀)) ^ (k' + 1) :=
    pow_nonneg (div_nonneg (div_nonneg (div_nonneg one_pos.le (by linarith)) v0.le) (div_nonneg (by linarith) v0.le)) _
  have key := gaussian_tail_uncond q (by exact_mod_cast q0.ne') red ker Z k' hk τ₀ Ω 40.63 10.41 (2 ^ 162 - 1) (Ω / √162) 108 κ₀ _ _
    0.762 β₀ (by linarith) (by norm_num) (by positivity) (by norm_num) hq (by nlinarith) (by norm_num) (by rw [places]; norm_num)
    (by rw [places]
        calc _ ≤ (2 : ℝ) ^ 81 * 162 ^ 81 * (2 ^ 162 - 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sd (by norm_num)) (by norm_num)
          _ < (3.1415 * 40.63 ^ 2) ^ 81 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_right pi_gt_d4.le (by norm_num)) _)
    (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
    κ₀_pos (by linarith) (wide K) rfl rfl
    (by rw [le_div_iff₀ v0]
        calc _ ≤ (2 ^ 162 - 1 : ℝ) * (1 / 162 ^ 81) := mul_le_mul_of_nonneg_left v1 (by norm_num)
          _ ≤ 1 / 2 := by norm_num
          _ ≤ _ := by linarith)
    (by norm_num) (by norm_num) (fun _ => (2 ^ 162)⁻¹)
    (by rw [sum_const, card_univ, hF, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; exact ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    _ (fun _ => le_rfl) l c'' hl (fun x i => ideal (l x i))
    (fun x i d => by rw [ideal, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.normalize_apply, div_eq_mul_inv])
    φ0 φ0'' φ P v v'' (fun ω h => ⟨(hP ω h).1, (hP ω h).2.2⟩)
    (fun ω h => ⟨(hP ω h).2.1, (sum_le_sum fun i _ => hc ω.1 i).trans (by
      have : (k' : ℝ) ≤ 140 := by exact_mod_cast hk'
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith)⟩) μ hμ _ _ rfl rfl
  rw [pi', places] at key
  have inv : ∀ n : ℕ, ((2 : ENNReal) ^ n)⁻¹ = ENNReal.ofReal (2 ^ n)⁻¹ := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have e1 : exp π ≤ 25 := by
    have : exp π ≤ exp 1 ^ 3 * exp 0.15 := by
      rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.2; push_cast; linarith [pi_lt_d2]
    have a : exp (0.15 : ℝ) ≤ 1 / (1 - 0.15) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    calc _ ≤ (2.7183 : ℝ) ^ 3 * (1 / (1 - 0.15)) := this.trans (by gcongr; linarith [exp_one_lt_d9])
      _ ≤ _ := by norm_num
  have e2 : exp (-(0.762 * 10.41 ^ 2 * π)) ≤ 0.36788 ^ 259 * (1 / 1.48) := by
    have : exp (-(0.762 * 10.41 ^ 2 * π)) ≤ exp (-1) ^ 259 * exp (-0.4) := by
      rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.2; push_cast; nlinarith [pi_gt_d4]
    have a : exp (-0.4 : ℝ) ≤ 1 / 1.48 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 0.4) (by norm_num); linarith
    exact this.trans (by gcongr; linarith [exp_neg_one_lt_d9])
  have g1 : ENNReal.ofReal (exp (-(0.762 * 10.41 ^ 2 * π)) * (1 / (1 - β₀) / vol K κ₀ / ((1 - β₀ / (1 - β₀)) / vol K κ₀)) ^ (k' + 1) /
      (1 - 0.762) ^ 81) ≤ (2 ^ 175)⁻¹ := by
    rw [inv]; refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (0.36788 : ℝ) ^ 259 * (1 / 1.48) * 1.03 / (1 - 0.762) ^ 81 :=
          div_le_div_of_nonneg_right (mul_le_mul e2 ra r0 (by norm_num)) (by norm_num)
      _ ≤ _ := by norm_num
  refine key.imp (fun h => h.trans (add_le_add (max_le ?_ ?_) g1)) fun ⟨u, y, y'', h⟩ => ⟨u, y, y'', h.trans g1⟩
  · calc _ ≤ ENNReal.ofReal (28 * (2 ^ 162)⁻¹) := ENNReal.ofReal_le_ofReal (by
          calc _ ≤ (25 : ℝ) * 1.03 / (2 ^ 162 - 1) := div_le_div_of_nonneg_right (mul_le_mul e1 ra r0 (by norm_num)) (by norm_num)
            _ ≤ _ := by norm_num)
      _ = 4 * (7 : ℕ) * (2 ^ 162)⁻¹ := by rw [inv, ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  · gcongr; exact le_mul_of_one_le_left' (by norm_num)
example : IsCyclotomicExtension {163} ℚ (CyclotomicField 163 ℚ) := CyclotomicField.isCyclotomicExtension 163 ℚ
end RingViewTails
#print axioms RingViewTails.residue_field
#print axioms RingViewTails.ring_half
