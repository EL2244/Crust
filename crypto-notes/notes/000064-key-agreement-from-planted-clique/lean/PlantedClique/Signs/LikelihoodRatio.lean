import PlantedClique.Signs.Tails
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Divergence.Binary

/-!
# Likelihood ratios (Lemma 13.1)

Changing the means of independent signs from `a` to `a + e` multiplies the probability of `y` by ∏ (1 + eᵢ ỹᵢ), where ỹᵢ
is the sign, centered and scaled. Different products of the ỹᵢ are uncorrelated. So if `e` is random, the distance
between two such laws is governed by the moments of `e`.

We prove variants of parts (a) and (c) of the lemma in this way, and part (b) by Pinsker's inequality. Only our proof of
Lemma 14.10 needs part (b). In Part II, note 000188's cruder bound `close_signs` is enough.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

/-! ## One sign -/

/-- The paper's ỹ: a sign of mean `a`, centered and divided by its variance. -/
def centeredSign (a : ℝ) (b : Bool) : ℝ := (sgn b - a) / (1 - a ^ 2)

private theorem le_one_sub_sq {a : ℝ} (ha : |a| ≤ 1 / 2) : 3 / 4 ≤ 1 - a ^ 2 := by
  linarith [sq_abs a, pow_le_pow_left₀ (abs_nonneg a) ha 2]

theorem ex_centeredSign {a : ℝ} (ha : |a| ≤ 1 / 2) : (randomSign a).ex (centeredSign a) = 0 := by
  simp only [ex_randomSign, clip_of_abs_le (ha.trans (by norm_num)), centeredSign, sgn_true, sgn_false]
  ring

theorem ex_centeredSign_sq_le {a : ℝ} (ha : |a| ≤ 1 / 2) : ((randomSign a).ex fun b => centeredSign a b ^ 2) ≤ 4 / 3 :=
  calc _ = 1 / (1 - a ^ 2) := by
        have : 1 - a ^ 2 ≠ 0 := by linarith [le_one_sub_sq ha]
        simp only [ex_randomSign, clip_of_abs_le (ha.trans (by norm_num)), centeredSign, sgn_true, sgn_false]
        field_simp
        ring
    _ ≤ 4 / 3 := by grw [← le_one_sub_sq ha, one_div_div]

/-! ## The likelihood ratio as a polynomial -/

variable {I : Type} [Fintype I] {a : I → ℝ}

/-- The product of the ỹᵢ over a set `S`. -/
def centeredProduct (a : I → ℝ) (S : Finset I) (y : I → Bool) : ℝ := ∏ i ∈ S, centeredSign (a i) (y i)

/-- **Lemma 13.1(a),** for a change `e` of at most 1/2 in each mean. The likelihood ratio is a polynomial in `e`. -/
theorem ex_signs_add (ha : ∀ i, |a i| ≤ 1 / 2) {e : I → ℝ} (he : ∀ i, |e i| ≤ 1 / 2) (f : (I → Bool) → ℝ) :
    (signs (a + e)).ex f = (signs a).ex fun y => f y * ∑ S, (∏ i ∈ S, e i) * centeredProduct a S y := by
  classical
  have one (i : I) (b : Bool) :
      (1 + (a i + e i) * sgn b) / 2 = (1 + a i * sgn b) / 2 * (1 + e i * centeredSign (a i) b) := by
    have : 1 - a i ^ 2 ≠ 0 := by linarith [le_one_sub_sq (ha i)]
    cases b <;> simp only [centeredSign, sgn_true, sgn_false] <;> field_simp <;> ring
  have ratio (y) : (signs (a + e)).mass y = (signs a).mass y * ∏ i, (1 + e i * centeredSign (a i) (y i)) := by
    rw [mass_signs_eq_prod fun i => (ha i).trans (by norm_num), ← prod_mul_distrib,
      mass_signs_eq_prod (m := a + e) fun i => (abs_add_le _ _).trans (by linarith [ha i, he i])]
    exact prod_congr rfl fun i _ => one i (y i)
  simp only [Law.ex_eq_sum_mass, ratio, prod_one_add, powerset_univ, prod_mul_distrib, centeredProduct]
  exact sum_congr rfl fun y _ => by ring

/-- Different products are uncorrelated, because some centered sign occurs in only one of them. -/
theorem ex_centeredProduct_mul (ha : ∀ i, |a i| ≤ 1 / 2) {S T : Finset I} (ne : T ≠ S) :
    ((signs a).ex fun y => centeredProduct a S y * centeredProduct a T y) = 0 := by
  classical
  obtain ⟨i, differ⟩ := not_forall.1 (mt Finset.ext ne)
  have independent := Law.ex_pi_prod (fun i => randomSign (a i)) fun i b =>
    (if i ∈ S then centeredSign (a i) b else 1) * if i ∈ T then centeredSign (a i) b else 1
  simp only [prod_mul_distrib, prod_ite_mem, univ_inter] at independent
  refine independent.trans (prod_eq_zero (mem_univ i) ?_)
  by_cases inside : i ∈ S
  · simpa only [inside, show i ∉ T by tauto, ite_true, ite_false, mul_one] using ex_centeredSign (ha i)
  · simpa only [inside, show i ∈ T by tauto, ite_true, ite_false, one_mul] using ex_centeredSign (ha i)

theorem ex_centeredProduct_sq_le (ha : ∀ i, |a i| ≤ 1 / 2) (S : Finset I) :
    ((signs a).ex fun y => centeredProduct a S y ^ 2) ≤ (4 / 3) ^ #S := by
  simp only [centeredProduct, ← prod_pow]
  rw [signs, Law.ex_pi_prod_finset _ S fun i b => centeredSign (a i) b ^ 2, ← prod_const]
  exact prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) fun i _ => ex_centeredSign_sq_le (ha i)

/-- Our form of the bound in **Lemma 13.1(a).** It bounds the mean square of any polynomial in the ỹᵢ in terms of its
coefficients. -/
theorem ex_centered_polynomial_sq_le (ha : ∀ i, |a i| ≤ 1 / 2) (d : Finset I → ℝ) :
    ((signs a).ex fun y => (∑ S, d S * centeredProduct a S y) ^ 2) ≤ ∑ S, (4 / 3) ^ #S * d S ^ 2 :=
  calc _ = ∑ S, ((signs a).ex fun y => centeredProduct a S y ^ 2) * d S ^ 2 := by
        simp only [sq, sum_mul_sum, Law.ex_sum, mul_mul_mul_comm (d _), Law.ex_const_mul]
        refine sum_congr rfl fun S _ => (sum_eq_single_of_mem S (mem_univ _) fun T _ ne => ?_).trans (mul_comm _ _)
        rw [ex_centeredProduct_mul ha ne, mul_zero]
    _ ≤ _ := by grw [ex_centeredProduct_sq_le ha]

/-! ## Two consequences -/

/-- The mean product of the entries in `S` of a random vector. -/
def mixedMoment (μ : Law (I → ℝ)) (S : Finset I) : ℝ := μ.ex fun e => ∏ i ∈ S, e i

/-- Two random changes of the means give close laws, if the changes have nearly the same moments. -/
theorem close_of_moments (ha : ∀ i, |a i| ≤ 1 / 2) {μ ν : Law (I → ℝ)} (hμ : ∀ e ∈ μ.support, ∀ i, |e i| ≤ 1 / 2)
    (hν : ∀ e ∈ ν.support, ∀ i, |e i| ≤ 1 / 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (near : ∑ S, (4 / 3) ^ #S * (mixedMoment μ S - mixedMoment ν S) ^ 2 ≤ δ ^ 2) :
    Close δ (μ.bind fun e => signs (a + e)) (ν.bind fun e => signs (a + e)) := by
  classical
  -- The likelihood ratio of a mixture has the moments as its coefficients.
  have mixture {μ : Law (I → ℝ)} (hμ : ∀ e ∈ μ.support, ∀ i, |e i| ≤ 1 / 2) (f) : (μ.bind fun e => signs (a + e)).ex f
      = (signs a).ex fun y => f y * ∑ S, mixedMoment μ S * centeredProduct a S y := by
    rw [Law.ex_bind, μ.ex_congr_support fun e mem => ex_signs_add ha (hμ e mem) f, Law.ex_comm]
    simp only [mixedMoment, Law.ex_const_mul, Law.ex_sum, Law.ex_mul_const]
  intro E
  rw [Law.pr_eq, Law.pr_eq, mixture hμ, mixture hν, ← Law.ex_sub]
  simp only [← mul_sub, ← sum_sub_distrib, ← sub_mul]
  -- The difference of the two ratios has a small mean square, so it has a small mean on any event.
  refine abs_le_of_sq_le_sq ?_ hδ
  grw [Law.ex_sq_le, ← near, ← ex_centered_polynomial_sq_le ha]
  exact Law.ex_mono _ fun y => by split_ifs <;> simp [sq_nonneg]

/-- The likelihood ratio against uniform signs is at most exp ⟨a, y⟩. -/
theorem mass_signs_le_exp_mul (ha : ∀ i, |a i| ≤ 1) (y : I → Bool) :
    (signs a).mass y ≤ Real.exp (a ⬝ᵥ fun i => sgn (y i)) * (unif _).mass y :=
  calc (signs a).mass y = (∏ i, (1 + a i * sgn (y i))) * (unif _).mass y := by
        rw [← signs_zero, mass_signs_eq_prod ha, mass_signs_eq_prod (by simp), ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by ring
    _ ≤ _ := by
        gcongr
        exact Real.prod_one_add_le_exp_sum_of_neg_one_le _ fun i _ => neg_le_of_abs_le (by simpa using ha i)

/-- A variant of **Lemma 13.1(c),** for very short means. Apart from an exponentially rare event, the likelihood ratio
against uniform signs is at most 2. -/
theorem signs_below_unif {t : ℝ} (ht : 1 ≤ t) (short : l2Norm a ≤ 1 / (4 * t)) :
    Below 2 (2 * Real.exp (-(t ^ 2 / 2))) (signs a) (unif _) := by
  classical
  have quarter : l2Norm a ≤ 1 / 4 := by grw [short, ← ht, mul_one]
  have bounded (i : I) : |a i| ≤ 1 := by linarith [abs_apply_le_l2Norm a i]
  -- The rare event is that ⟨a, y⟩ is more than 1/4 away from its mean |a|².
  have rare := (around_signs bounded).tail a (σ := 1 / (4 * t)) (t := t) (by positivity)
    (by rw [one_mul, dotProduct_self_eq_l2Norm_sq]; gcongr) (by positivity)
  rw [show t * (1 / (4 * t)) = 1 / 4 by field_simp, Law.pr_map, dotProduct_self_eq_l2Norm_sq] at rare
  refine .of_mass_le zero_le_two rare fun y near => (mass_signs_le_exp_mul bounded y).trans ?_
  gcongr
  calc _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 <| by
        linarith [le_of_abs_le (not_lt.1 near), pow_le_pow_left₀ (l2Norm_nonneg a) quarter 2]
    _ ≤ 2 := by linarith [Real.exp_le_one_add_add_sq (x := 1 / 2) (by norm_num)]

/-! ## Statistical distance -/

/-- **Lemma 13.1(b),** with the constant 1 for 2. The divergences of the single signs add up, and then Pinsker's
inequality applies. -/
theorem close_signs_l2Norm (ha : ∀ i, |a i| ≤ 1 / 2) (b : I → ℝ) : Close (l2Norm (b - a)) (signs b) (signs a) := by
  have each (i : I) : KLAtMost (randomSign (b i)) (randomSign (a i)) (2 * (b i - a i) ^ 2) := by
    have clipped := sq_le_sq.2 (abs_clip_sub_clip_le (b i) (a i))
    rw [clip_of_abs_le (by linarith [ha i] : |a i| ≤ 1)] at clipped
    obtain ⟨_, _⟩ := abs_le.1 (abs_clip_le (b i))
    obtain ⟨low, high⟩ := abs_le.1 (ha i)
    obtain ⟨p₀, p₁⟩ : 0 ≤ (1 + clip (b i)) / 2 ∧ (1 + clip (b i)) / 2 ≤ 1 := ⟨by linarith, by linarith⟩
    obtain ⟨q₀, q₁⟩ : 0 < (1 + a i) / 2 ∧ (1 + a i) / 2 < 1 := ⟨by linarith, by linarith⟩
    have variance : 1 / 8 ≤ (1 + a i) / 2 * (1 - (1 + a i) / 2) := by nlinarith only [low, high]
    rw [← randomSign_clip (b i)]
    refine (klAtMost_coin p₀ p₁ q₀ q₁).mono ?_
    grw [binaryKL_le_sq_div p₀ p₁ q₀ q₁, ← variance]
    linarith
  exact (KLAtMost.pi each).close.mono (by simp [l2Norm_real, ← mul_sum])

end PlantedClique
