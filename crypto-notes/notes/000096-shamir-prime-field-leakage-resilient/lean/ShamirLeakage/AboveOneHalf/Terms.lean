import ShamirLeakage.AboveOneHalf.Weights
import ShamirLeakage.Relations.Count

/-!
# A few large terms, and a sea of small ones

A relation whose weights are almost all large takes its coefficients from short lists, so by list recovery there are
only polynomially many of those, and each involves at least `t` shares. Above one half, the other terms add up to almost
nothing. This is the argument of Maji, Paskin-Cherniavsky, Suad and Wang.
-/

noncomputable section

namespace ShamirLeakage.AboveOneHalf

open Filter Finset Polynomial

section Terms

variable {p : ℕ} [Fact p.Prime] {I J T : Finset (ZMod p)} {k : ℕ} {c M : ℝ} {w : ZMod p → ZMod p → ℝ}
  {ξ : ZMod p → ZMod p} (away : 0 ∉ I)
include away

theorem eval_X_ne_zero (z : ZMod p) (hz : z ∈ I) : (X : (ZMod p)[X]).eval z ≠ 0 := by
  simpa using ne_of_mem_of_not_mem hz away

variable (hw : ∀ z, IsWeight c M (w z))
include hw

/-- A nontrivial relation involves more than `k` shares, and each of them costs a factor `c`. -/
theorem term_le (hξ : ξ ∈ (dualWords I X k).erase 0) : ∏ z ∈ I, w z (ξ z) ≤ c ^ (k + 1) := by
  have long : k < #{z ∈ I | ξ z ≠ 0} := lt_of_not_ge fun few => ne_of_mem_erase hξ <|
    eq_of_mem_dualWords (eval_X_ne_zero away) (mem_of_mem_erase hξ) zero_mem_dualWords few
      fun z hz ne => mem_filter.2 ⟨hz, ne⟩
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq (n := k + 1) long
  rw [← size]
  exact prod_le_pow_of_small (fun z => (hw z).nonneg _) (fun z => (hw z).le_one _) (sub.trans (filter_subset _ _))
    fun z hz => (hw z).le_of_ne_zero _ (mem_filter.1 (sub hz)).2

variable (hM : 1 ≤ M)
include hM

/-- Parseval's identity bounds the squares of the weights, on any set of parties that determines the relation. -/
theorem sum_sq_le (sub : J ⊆ I) (many : #I ≤ #J + k) : ∑ ξ ∈ dualWords I X k, (∏ z ∈ J, w z (ξ z)) ^ 2 ≤ M ^ #I := by
  have rest := card_sdiff_add_card_eq_card sub
  simp only [← Finset.prod_pow]
  calc _ ≤ ∏ z ∈ J, ∑ a, w z a ^ 2 :=
        sum_dualWords_le (w := fun z a => w z a ^ 2) (eval_X_ne_zero away) (fun _ _ => sq_nonneg _) (by omega)
    _ ≤ ∏ _z ∈ J, M := Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) fun z _ => (hw z).sum_sq_le
    _ ≤ _ := (prod_const M).trans_le (pow_le_pow_right₀ hM (card_le_card sub))

/-- Above one half, two disjoint sets of parties outside `T` each determine the relation. This is the step that fails
below one half. -/
theorem sum_outside_le (sub : T ⊆ I) (le : k ≤ #I) (half : #I + #T ≤ 2 * k) :
    ∑ ξ ∈ dualWords I X k, ∏ z ∈ I \ T, w z (ξ z) ≤ M ^ #I := by
  have := card_sdiff_add_card_eq_card sub
  obtain ⟨J, hJ, size⟩ := exists_subset_card_eq (s := I \ T) (n := #I - k) (by omega)
  have := card_sdiff_add_card_eq_card hJ
  have first := sum_sq_le (k := k) away hw hM (hJ.trans sdiff_subset) (by omega)
  have second := sum_sq_le (J := (I \ T) \ J) (k := k) away hw hM (sdiff_subset.trans sdiff_subset) (by omega)
  have mean := sum_le_sum (s := dualWords I X k) fun ξ _ =>
    two_mul_le_add_sq (∏ z ∈ (I \ T) \ J, w z (ξ z)) (∏ z ∈ J, w z (ξ z))
  simp only [mul_assoc, prod_sdiff hJ, ← Finset.mul_sum, sum_add_distrib] at mean
  linarith

end Terms

/-- Up to a scaling of the coordinates, the linear relations form a Reed–Solomon code. So by Theorem 10.1, only
polynomially many take seven eighths of their coefficients from lists of constant size. -/
theorem few_listed_relations (ℓ : ℕ) : ∃ D : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)) (k : ℕ), #I = n → n < p → 0 ∉ I → n ≤ 2 * k →
    ∀ S : ZMod p → Finset (ZMod p), (∀ z, #(S z) ≤ ℓ) →
    ∀ 𝓑 ⊆ dualWords I X k, (∀ ξ ∈ 𝓑, #{z ∈ I | ξ z ∉ S z} ≤ n / 8) → #𝓑 ≤ n ^ D := by
  obtain ⟨D, recover⟩ := reed_solomon_list_recovery (1 / 2) (7 / 8) ℓ (by norm_num) (by norm_num)
  refine ⟨D, recover.mono ?_⟩
  rintro _ recover p _ I k rfl hp away half S short 𝓑 sub listed
  choose! g low values using fun ξ (hξ : ξ ∈ 𝓑) => (mem_dualWords.1 (sub hξ)).2.exists_numerator
  have injective : Set.InjOn g 𝓑 := fun ξ hξ ζ hζ same =>
    eq_of_mem_dualWords (K := ∅) (eval_X_ne_zero away) (sub hξ) (sub hζ) k.zero_le fun z hz ne =>
      (ne <| mul_right_cancel₀ (eval_X_ne_zero away z hz) <|
        mul_right_cancel₀ (Lagrange.prod_sub_ne_zero (Set.injOn_id _) hz) <|
        (values ξ hξ z hz).symm.trans (same ▸ values ζ hζ z hz)).elim
  rw [← card_image_of_injOn injective]
  refine recover p I rfl hp (fun z => (S z).image (· * z * ∏ y ∈ I.erase z, (z - y)))
    (fun z => card_image_le.trans (short z)) _ (forall_mem_image.2 fun ξ hξ => ?_)
  have degree : (2 * (g ξ).natDegree : ℝ) ≤ #I := by
    have := low ξ hξ
    exact_mod_cast (by omega : 2 * (g ξ).natDegree ≤ #I)
  have most : (7 * #I : ℝ) ≤ 8 * #{z ∈ I | ξ z ∈ S z} := by
    have := listed ξ hξ
    have := card_filter_add_card_filter_not (s := I) fun z => ξ z ∈ S z
    exact_mod_cast (by omega : 7 * #I ≤ 8 * #{z ∈ I | ξ z ∈ S z})
  refine ⟨by linarith, le_trans (b := (#{z ∈ I | ξ z ∈ S z} : ℝ)) (by linarith) (Nat.cast_le.2 ?_)⟩
  exact card_le_card (monotone_filter_right I fun z hz mem => mem_image.2 ⟨_, mem, by rw [values ξ hξ z hz, eval_X]⟩)

/-- If `k` exceeds `n / 2` by a constant fraction of `n`, the sum over the nontrivial relations is polynomially many
terms of size `c ^ (k + 1)` and a negligible remainder. -/
theorem sum_terms_le {M : ℝ} (hM : 1 ≤ M) {N : ℕ} (hN : 8 ≤ N) : ∃ D : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)) (k : ℕ), #I = n → n < p → 0 ∉ I → k ≤ n → n + n / N ≤ 2 * k →
    ∀ (c : ℝ) (w : ZMod p → ZMod p → ℝ), (∀ z, IsWeight c M (w z)) →
      ∑ ξ ∈ (dualWords I X k).erase 0, ∏ z ∈ I, w z (ξ z) ≤ n ^ D * c ^ (k + 1) + 2⁻¹ ^ n := by
  obtain ⟨η, hη⟩ : ∃ η, η = (4 * M)⁻¹ ^ (2 * N) := ⟨_, rfl⟩
  have pos : 0 < η := by rw [hη]; positivity
  obtain ⟨ℓ, hℓ⟩ := exists_nat_ge (M / η ^ 2)
  obtain ⟨D, count⟩ := few_listed_relations ℓ
  refine ⟨D, ?_⟩
  filter_upwards [count, eventually_ge_atTop N]
  rintro _ count large p _ I k rfl hp away le half c w hw
  have hc : 0 ≤ c := ((hw 0).nonneg 1).trans ((hw 0).le_of_ne_zero 1 one_ne_zero)
  have short (z) : #{a ∈ univ | η ≤ w z a} ≤ M / η ^ 2 := by
    rw [le_div_iff₀ (pow_pos pos 2), ← nsmul_eq_mul, ← sum_const]
    exact ((sum_le_sum fun a ha => pow_le_pow_left₀ pos.le (mem_filter.1 ha).2 2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)).trans (hw z).sum_sq_le
  rw [← sum_filter_add_sum_filter_not _ fun ξ : ZMod p → ZMod p => #{z ∈ I | w z (ξ z) < η} < #I / N]
  refine add_le_add ?_ ?_
  · -- The large terms.
    refine (sum_le_sum fun ξ hξ => term_le away hw (mem_filter.1 hξ).1).trans ?_
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_pow]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 <| count p I k rfl hp away (Nat.le_of_add_right_le half) _
      (fun z => Nat.cast_le.1 ((short z).trans hℓ)) _ ((filter_subset _ _).trans (erase_subset _ _)) fun ξ hξ => ?_)
      (pow_nonneg hc _)
    simpa using (mem_filter.1 hξ).2.le.trans (Nat.div_le_div_left hN (by norm_num))
  -- The small terms.
  have many : #I ≤ 2 * N * (#I / N) := by
    linarith [Nat.lt_mul_div_succ #I (by omega : 0 < N), Nat.le_mul_of_pos_right N (Nat.div_pos large (by omega))]
  calc _ ≤ 2 ^ #I * M ^ #I * η ^ (#I / N) :=
        sum_small_terms_le (fun z => (hw z).nonneg) pos.le (pow_nonneg (by linarith) _)
          (fun ξ hξ => le_of_not_gt (mem_filter.1 hξ).2) fun T sub size =>
            (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset _ _))
              fun _ _ _ => prod_nonneg fun z _ => (hw z).nonneg _).trans
                (sum_outside_le away hw hM sub le (size ▸ half))
    _ ≤ (2 * M) ^ #I * (4 * M)⁻¹ ^ #I := by
        rw [hη, ← pow_mul, ← mul_pow 2 M]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) many)
          (pow_nonneg (by positivity) _)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp; norm_num

end ShamirLeakage.AboveOneHalf
