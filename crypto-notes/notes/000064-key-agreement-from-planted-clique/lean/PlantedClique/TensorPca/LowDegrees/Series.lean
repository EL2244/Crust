import PlantedClique.Contiguity.Remainder
import PlantedClique.TensorPca.LowDegrees.Faint

/-!
# Lemma 14.9 for tests on signs

The mean of a test on signs of mean `θ S` is a polynomial in `θ`. If `S` is tame, each term of constant degree is small
by the moments of `S`. All the other terms together make the remainder, which is small because the signs are faint. That
is Step 2 of the paper, which we take from Part II (`faint_remainder`): a circuit can estimate the remainder, and the
remainder is small on uniform signs.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Cube Filter Finset Matrix MeasureTheory

variable {I : Type} [Fintype I] {n j : ℕ} {Λ : ℝ} {μ : Random (I → ℝ)}

/-- The products of `d` different entries of `S`. -/
def products (d : ℕ) (S : I → ℝ) (V : powersetCard d (univ : Finset I)) : ℝ := ∏ i ∈ V.1, S i

/-- They are some of the entries of a tensor power. -/
theorem Tame.products (h : Tame n j Λ μ) (d : ℕ) : Tame n (d * j) (Λ ^ d) (μ.map (products d)) := by
  have listed (V : powersetCard d (univ : Finset I)) : V.1 ≃ Fin d := V.1.equivFinOfCardEq (mem_powersetCard.1 V.2).2
  have members (V) (i : I) : i ∈ V.1 ↔ ∃ l, ((listed V).symm l).1 = i :=
    ⟨fun mem => ⟨listed V ⟨i, mem⟩, by simp⟩, fun ⟨l, e⟩ => e ▸ ((listed V).symm l).2⟩
  have selected := (h.power d).reindex (e := fun V l => ((listed V).symm l).1) fun V V' same =>
    Subtype.ext (Finset.ext fun i => by simp only [members, show ∀ l, _ = _ from congrFun same])
  rw [μ.map_map] at selected
  exact congrArg μ.map (funext₂ fun S V => ((listed V).symm.prod_comp (S ·)).trans (prod_coe_sort V.1 S)) ▸ selected

/-- The term of degree `d` is a linear form in these products, whose coefficients are short by Parseval's identity. -/
theorem exists_level_form {f : (I → Bool) → ℝ} (bounded : ∀ y, |f y| ≤ 1) (d : ℕ) :
    ∃ u, l2Norm u ≤ 1 ∧ ∀ S, (∀ i, |S i| ≤ 1) → (signs S).ex (level d f) = u ⬝ᵥ products d S := by
  refine ⟨fun V => coeff f V.1 * (-1) ^ #V.1, (l2Norm_le_iff zero_le_one).2 ?_, fun S hS => ?_⟩
  · simpa [sum_attach _ (coeff f · ^ 2)] using (sum_coeff_sq_le f (powersetCard d univ)).trans
      (Law.ex_le_const _ fun y => (sq_le_one_iff_abs_le_one _).2 (bounded y))
  have mean (i : I) : (randomSign (S i)).ex bitSign = -1 * S i := by
    rw [ex_randomSign, clip_of_abs_le (hS i)]; simp; ring
  unfold level part chi
  rw [Law.ex_sum, ← sum_coe_sort]
  refine sum_congr rfl fun V _ => ?_
  rw [Law.ex_const_mul, signs, Law.ex_pi_prod_finset _ V.1 fun _ => bitSign]
  simp only [mean, prod_mul_distrib, prod_const, products, mul_assoc]

/-- **Lemma 14.9(i), on signs.** The term of degree `d` is `O(Λ ^ d)` on average. -/
theorem tame_level (j d : ℕ) : ∃ c : ℕ, ∀ (I : Type) [Fintype I] (n : ℕ) (Λ : ℝ) (μ : Random (I → ℝ))
    (f : (I → Bool) → ℝ), 0 < n → 0 < Λ → Tame n j Λ μ → (∀ᵐ S ∂μ.toMeasure, ∀ i, |S i| ≤ 1) → (∀ y, |f y| ≤ 1) →
      μ.MeanLE (fun S => (signs S).ex (level d f)) (c * Λ ^ d) := by
  obtain ⟨c, pos, moments⟩ := tame_moments (d * j) 1
  refine ⟨c, fun I _ n Λ μ f hn hΛ tame means bounded => ?_⟩
  obtain ⟨u, short, form⟩ := exists_level_form bounded d
  have measurable : Measurable (products (I := I) d) := by unfold products; fun_prop
  have square := (Random.MeanLE.map_iff measurable).1 (moments _ n _ _ u hn (by positivity) (tame.products d) short)
  refine .of_sq ((square.of_le (means.mono fun S hS => by rw [form S hS, abs_sq])).mono ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (Nat.one_le_cast.2 pos) two_ne_zero) (by positivity)

/-- **Lemma 14.9(ii), on signs,** for the mean of the remainder given `S`. On average over `S`, the terms of degree
above `D` add up to `O(θ ^ (D + 1))` and a negligible error. -/
theorem tame_remainder (odd : HardAtOddOrders) (j C D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I]
    (μ : Random (I → ℝ)) (f : (I → Bool) → ℝ), Fintype.card I ≤ n ^ C → Tame n j (1 / (n * √n)) μ →
    Tossable (n ^ C) f → ∀ θ : ℝ, |θ| ≤ 1 →
      μ.MeanLE (fun S => (signs S).ex (remainder D θ f)) (3 * |θ| ^ (D + 1) + 1 / (n ^ (C + 1) : ℕ)) := by
  obtain ⟨K, small⟩ := faint_remainder D
  filter_upwards [faint_of_tame odd j ((C + 1) * K + C), eventually_ge_atTop 2]
    with n faint hn I _ μ f few tame test θ hθ
  have pos : 0 < n := by omega
  have larger := Nat.pow_le_pow_right pos C.le_succ
  have faint : Faint ((n ^ (C + 1)) ^ K) (μ.mixture signs) :=
    (faint I μ (few.trans (Nat.pow_le_pow_right pos (by omega))) tame).mono (by positivity)
      (pow_mul n _ K ▸ Nat.pow_le_pow_right pos (by omega))
  exact (meanLE_ex_signs μ _).mono
    (small I _ _ f (hn.trans (Nat.le_self_pow C.succ_ne_zero n)) (few.trans larger) faint (test.mono larger) θ hθ)

/-- The terms of degree `D` or more in the mean of `f` on signs of mean `θ S`. -/
def highTerms (f : (I → Bool) → ℝ) (D : ℕ) (θ : ℝ) (S : I → ℝ) : ℝ :=
  (signs fun i => θ * S i).ex f - ∑ d ∈ range D, θ ^ d * (signs S).ex (level d f)

/-- They consist of the first `C + 1` of them, and a remainder. -/
theorem highTerms_eq {θ : ℝ} {S : I → ℝ} (hθ : |θ| ≤ 1) (hS : ∀ i, |S i| ≤ 1) (f : (I → Bool) → ℝ) (D C : ℕ) :
    highTerms f D θ S = ∑ i ∈ range (C + 1), θ ^ (D + i) * (signs S).ex (level (D + i) f)
      + (signs S).ex (remainder (D + C) θ f) := by
  rw [highTerms, ex_signs_expansion hθ hS (D + C), add_assoc D, sum_range_add]
  ring

/-- The weight is below `1 / n` by a factor `√n`, which absorbs the constants in the bounds on the first terms. -/
private theorem sum_levels_le {D L : ℕ} {c : ℕ → ℕ} {θ : ℝ} (hD : 1 ≤ D) (hn : 1 ≤ n) (nonneg : 0 ≤ θ) (weak : θ ≤ 1)
    (absorbs : (∑ i ∈ range L, c (D + i) : ℕ) ≤ √n) :
    ∑ i ∈ range L, θ ^ (D + i) * (c (D + i) * (1 / (n * √n)) ^ (D + i)) ≤ (θ / n) ^ D := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have root : 1 ≤ √n := Real.one_le_sqrt.2 one
  have ratio : θ * (1 / (n * √n)) ≤ 1 :=
    mul_le_one₀ weak (by positivity) (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le one root) (by positivity))
  calc _ ≤ ∑ i ∈ range L, c (D + i) * (θ * (1 / (n * √n))) ^ D := sum_le_sum fun i _ => by
        grw [mul_left_comm, ← mul_pow, pow_le_pow_of_le_one (by positivity) ratio (D.le_add_right i)]
    _ ≤ √n ^ D * (θ * (1 / (n * √n))) ^ D := by
        grw [← sum_mul, ← Nat.cast_sum, absorbs, ← le_self_pow₀ root (by omega : D ≠ 0)]
    _ = (θ / n) ^ D := by rw [← mul_pow]; exact congrArg (· ^ D) (by field_simp)

/-- **The two parts together.** For every `D ≥ 1`, the terms of degree `D` or more add up to at most `(θ / n) ^ D` and a
negligible error. -/
theorem low_degrees_on_signs (odd : HardAtOddOrders) (j C : ℕ) {D : ℕ} (hD : 1 ≤ D) : ∀ᶠ n : ℕ in atTop,
    ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)) (f : (I → Bool) → ℝ), Fintype.card I ≤ n ^ C →
      Tame n j (1 / (n * √n)) μ → (∀ᵐ S ∂μ.toMeasure, ∀ i, |S i| ≤ 1) → Tossable (n ^ C) f →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / n → μ.MeanLE (highTerms f D θ) ((θ / n) ^ D + 1 / n ^ C) := by
  choose c levels using tame_level j
  have large (k : ℕ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ k ≤ √n ∧ (1 / n : ℝ) ≤ 1 ∧
      3 * (1 / n : ℝ) ^ (D + C + 1) + 1 / (n ^ (C + 1) : ℕ) ≤ 1 / n ^ C := by growth
  filter_upwards [tame_remainder odd j C (D + C), large (∑ i ∈ range (C + 1), c (D + i))]
    with n remainders ⟨pos, absorbs, small, errors⟩ I _ μ f few tame means test θ nonneg weak
  have hθ := (abs_of_nonneg nonneg).trans_le weak
  -- Bound the first `C + 1` terms one by one, by part (i), and the others together, by part (ii).
  have first : μ.MeanLE (fun S => ∑ i ∈ range (C + 1), θ ^ (D + i) * (signs S).ex (level (D + i) f)) ((θ / n) ^ D) :=
    .mono (.sum _ fun i _ => (levels (D + i) I n _ μ f pos (by positivity) tame means test.bounded).const_mul
      (pow_nonneg nonneg (D + i))) (sum_levels_le hD pos nonneg (weak.trans small) absorbs)
  have others : μ.MeanLE (fun S => (signs S).ex (remainder (D + C) θ f)) (1 / n ^ C) :=
    (remainders I μ f few tame test θ (hθ.trans small)).mono (le_trans (by gcongr) errors)
  exact (first.add others).congr (means.mono fun S hS => highTerms_eq (hθ.trans small) hS f D C)
    (by unfold highTerms; fun_prop)

end PlantedClique.Pca
