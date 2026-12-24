import CliqueToHypergraph.Tensor.CentralLimit
import PlantedClique.Gaussians.Isometries
import PlantedClique.TensorPca.LowDegrees.Series

/-!
# From tests on signs back to tests on Gaussians

A sum of many biased signs, with some Gaussian noise added, is statistically close to a Gaussian. So to any polynomial
precision, a test on `S` plus Gaussian noise is a test on signs whose means are linear in `S`. This carries Lemma 14.9
over from signs, except that the polynomial which it gives is that of the test on signs, and not Taylor's.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph CliqueToHypergraph.Pca Filter Finset Matrix MeasureTheory

variable {I : Type} [Fintype I] {n j C R : ℕ} {Λ : ℝ} {μ : Random (I → ℝ)} {F : (I → ℝ) → ℝ}

/-! ## The test on signs -/

/-- The test `F`, on an input each of whose entries is made from `R²` signs and some noise. These two parts have the
variances `(3/5)²` and `(4/5)²`, which add up to 1. -/
def onSums (R : ℕ) (F : (I → ℝ) → ℝ) (y : I × Fin (R ^ 2) → Bool) : ℝ :=
  (gaussian I).ex fun g => F fun i => 3 / 5 / R * ∑ k, sgn (y (i, k)) + 4 / 5 * g i

/-- The means of the signs that make this input `S` plus noise. -/
def signMeans (R : ℕ) (S : I → ℝ) (q : I × Fin (R ^ 2)) : ℝ := S q.1 * (5 / 3 / R)

omit [Fintype I] in
@[fun_prop] theorem measurable_signMeans (R : ℕ) : Measurable fun S : I → ℝ => signMeans R S := by
  unfold signMeans; fun_prop

theorem abs_signMeans_le {S : I → ℝ} {B : ℝ} (short : l2Norm S ≤ B) (q) : |signMeans R S q| ≤ 2 * B / R := by
  rw [signMeans, abs_mul, abs_of_nonneg (a := (5 / 3 / R : ℝ)) (by positivity), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [abs_apply_le_l2Norm S q.1, l2Norm_nonneg S]) R.cast_nonneg

theorem abs_signMeans_le_one {S : I → ℝ} {B : ℝ} (short : l2Norm S ≤ B) (many : 2 * B ≤ R) (q) :
    |signMeans R S q| ≤ 1 :=
  (abs_signMeans_le short q).trans (div_le_one_of_le₀ many R.cast_nonneg)

/-- The test on signs is small, because its input is affine in the signs and the noise counts as coins. -/
theorem RealTest.tossable_onSums (h : RealTest n C F) (R : ℕ) :
    Tossable ((n + Fintype.card I * R ^ 2 + 2) ^ C) (onSums R F) := by
  have := h.measurable
  refine tossable_ex _ (fun g => ?_) (by fun_prop)
  simpa using h.tossable (I × Fin (R ^ 2)) (fun s i => 3 / 5 / R * ∑ k, s (i, k) + 4 / 5 * g i) (by fun_prop)

/-- Spreading each entry over many signs is an isometry times `5/3`, so the weight does not depend on their number. -/
theorem Tame.signMeans (h : Tame n j Λ μ) (pos : 0 < R) : Tame n j (Λ * (5 / 3)) (μ.map (signMeans R)) := by
  have length : l2Norm (fun _ : Fin (R ^ 2) => (5 / 3 / R : ℝ)) = 5 / 3 := by
    rw [l2Norm_const, Fintype.card_fin, Nat.cast_pow, Real.sqrt_sq R.cast_nonneg, Real.norm_of_nonneg (by positivity)]
    field_simp
  have product := h.tensor (.pure fun _ : Fin (R ^ 2) => 5 / 3 / R)
  flatten at product
  rwa [length] at product

/-- How far the mean of `F` on `S` plus noise is from that of the test on signs. -/
def limitError (R : ℕ) (F : (I → ℝ) → ℝ) (S : I → ℝ) : ℝ :=
  ((gaussian I).ex fun G => F (S + G)) - (signs (signMeans R S)).ex (onSums R F)

/-- By the central limit theorem of the companion note 000188, this error is `O(1 / R)`. -/
theorem abs_limitError_le : ∃ c : ℕ, ∀ (I : Type) [Fintype I] (F : (I → ℝ) → ℝ) (R : ℕ) (S : I → ℝ) (B : ℝ), IsTest F →
    0 < R → l2Norm S ≤ B → 2 * B ≤ R → |limitError R F S| ≤ Fintype.card I * ((3 * B + c) / R) := by
  refine central_limit.imp fun c limit I _ F R S B test pos short many => ?_
  have means := abs_signMeans_le_one short many
  have squares (q) : signMeans R S q ^ 2 ≤ 2 * B / R :=
    (sq_abs _).ge.trans ((pow_le_of_le_one (abs_nonneg _) (means q) two_ne_zero).trans (abs_signMeans_le short q))
  have sums (i : I) : 3 / 5 / R * ∑ k, signMeans R S (i, k) = S i := by simp [signMeans]; field_simp
  have close := limit I (Fin (R ^ 2)) F test _ means (3 / 5 / R) (by positivity) (by simp; field_simp)
  simp only [sums] at close
  calc _ ≤ _ := (abs_sub_comm _ _).trans_le close
    _ ≤ ∑ _q : I × Fin (R ^ 2), (4 * (3 / 5 / R) ^ 2 * (2 * B / R) + c * (3 / 5 / R) ^ 3 : ℝ) :=
        sum_le_sum fun q _ => by gcongr; exact squares q
    _ = Fintype.card I * ((72 / 25 * B + 27 / 125 * c) / R) := by simp; field_simp; ring
    _ ≤ _ := by gcongr _ * ((?_ + ?_) / _) <;> linarith [c.cast_nonneg (α := ℝ), l2Norm_nonneg S]

/-- So if the signal has polynomial length, then polynomially many signs are enough for any polynomial precision. -/
theorem exists_enough_signs (b C E : ℕ) : ∃ e : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] (F : (I → ℝ) → ℝ)
    (S : I → ℝ), Fintype.card I ≤ n ^ C → IsTest F → l2Norm S ≤ n ^ b →
      (∀ q, |signMeans (n ^ e) S q| ≤ 1) ∧ |limitError (n ^ e) F S| ≤ 1 / n ^ E := by
  obtain ⟨c, limit⟩ := abs_limitError_le
  obtain ⟨e, enough⟩ : ∃ e, ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 * (n : ℝ) ^ b ≤ (n ^ e : ℕ) ∧
      (n ^ C : ℕ) * ((3 * n ^ b + c : ℝ) / (n ^ e : ℕ)) ≤ 1 / n ^ E := ⟨E + C + b + 1, by growth⟩
  refine ⟨e, enough.mono fun n ⟨pos, many, precise⟩ I _ F S few test short => ⟨abs_signMeans_le_one short many, ?_⟩⟩
  exact (limit I F _ S _ test (Nat.pow_pos pos) short many).trans (le_trans (by gcongr) precise)

/-! ## Its polynomial -/

/-- How far the mean of `F` on `r S` plus noise is from the polynomial in `r` with the coefficients `a d S`, `d < D`. -/
def polynomialError (F : (I → ℝ) → ℝ) (D : ℕ) (a : ℕ → (I → ℝ) → ℝ) (r : ℝ) (S : I → ℝ) : ℝ :=
  ((gaussian I).ex fun G => F (r • S + G)) - ∑ d ∈ range D, r ^ d * a d S

/-- The coefficients that the test on signs has, read off at the strength `ρ`. -/
def signCoeff (R : ℕ) (ρ : ℝ) (F : (I → ℝ) → ℝ) (d : ℕ) (S : I → ℝ) : ℝ :=
  (signs (signMeans R (ρ • S))).ex (level d (onSums R F)) / ρ ^ d

@[fun_prop] theorem measurable_signCoeff (R : ℕ) (ρ : ℝ) (F : (I → ℝ) → ℝ) (d : ℕ) :
    Measurable fun S => signCoeff R ρ F d S := by
  unfold signCoeff; fun_prop

/-- With these coefficients, the error is that of the central limit theorem plus the high terms of the test on signs. -/
theorem meanLE_polynomialError {D : ℕ} {r ρ δ ε : ℝ} (hF : Measurable F) (hρ : ρ ≠ 0)
    (close : ∀ᵐ S ∂μ.toMeasure, |limitError R F (r • S)| ≤ δ)
    (high : (μ.map fun S => signMeans R (ρ • S)).MeanLE (highTerms (onSums R F) D (r / ρ)) ε) :
    μ.MeanLE (polynomialError F D (signCoeff R ρ F) r) (δ + ε) := by
  have scaled (S : I → ℝ) : (fun q => r / ρ * signMeans R (ρ • S) q) = signMeans R (r • S) :=
    funext fun q => by simp only [signMeans, Pi.smul_apply, smul_eq_mul]; field_simp
  unfold limitError at close
  have both := (Random.MeanLE.of_bounded close).add ((Random.MeanLE.map_iff (by fun_prop) high.measurable).1 high)
  simp only [highTerms, scaled, sub_add_sub_cancel] at both
  simp only [div_pow, div_mul_eq_mul_div, mul_div_assoc] at both
  exact both

/-- A signal of weight `O(n)` has polynomial length. -/
theorem eventually_tame_short (j c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)),
    Tame n j (c * n) μ → ∀ᵐ S ∂μ.toMeasure, l2Norm S ≤ n ^ (j + 2) := by
  have length : ∀ᶠ n : ℕ in atTop, 0 < n ∧ c * n * √n ^ j ≤ n ^ (j + 2) := by growth
  filter_upwards [length] with n ⟨pos, length⟩ I _ μ tame
  exact (tame.ae_l2Norm_le pos).mono fun _ short => short.trans length

/-- At the strength `1 / n³`, it gives signs whose means have the weight that `low_degrees_on_signs` asks for. -/
theorem eventually_tame_signMeans (j c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)) (R : ℕ),
    Tame n j (c * n) μ → 0 < R → Tame n j (1 / (n * √n)) (μ.map fun S => signMeans R ((1 / n ^ 3 : ℝ) • S)) := by
  have light : ∀ᶠ n : ℕ in atTop, 1 / n ^ 3 * (c * n) * (5 / 3) ≤ 1 / (n * √n) := by growth
  filter_upwards [light] with n light I _ μ R tame pos
  rw [← μ.map_map (g := signMeans R)]
  exact ((tame.smul _).signMeans pos).mono le_rfl (by rwa [abs_of_nonneg (by positivity)])

/-- The bound of `low_degrees`, with the error `δ`, holds for the polynomial whose coefficients are `a d S`, `d < D`. -/
structure Approximates (n D : ℕ) (δ : ℝ) (μ : Random (I → ℝ)) (F : (I → ℝ) → ℝ) (a : ℕ → (I → ℝ) → ℝ) : Prop where
  measurable : ∀ d, Measurable (a d)
  error : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / n ^ 4 → μ.MeanLE (polynomialError F D a r) ((n ^ 2 * r) ^ D + δ)

/-- **Some polynomial approximates the mean of a test.** Its coefficients depend on the precision that is asked for. -/
theorem exists_approximation (odd : HardAtOddOrders) (j c C E : ℕ) {D : ℕ} (hD : 1 ≤ D) : ∀ᶠ n : ℕ in atTop,
    ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)) (F : (I → ℝ) → ℝ), Fintype.card I ≤ n ^ C → Tame n j (c * n) μ →
      RealTest n C F → ∃ a, Approximates n D (2 * (1 / n ^ E)) μ F a := by
  -- We take `R = n ^ e`. Then `n ^ K` bounds the number of signs, the size of the test on them, and `n ^ E`.
  obtain ⟨e, enough⟩ := exists_enough_signs (j + 2) C E
  obtain ⟨K, sizes⟩ : ∃ K, ∀ n k, 2 ≤ n → k ≤ n ^ C →
      k * (n ^ e) ^ 2 + (n + k * (n ^ e) ^ 2 + 2) ^ C + n ^ E ≤ n ^ K := by
    apply Exists.intro
    intro n k hn hk
    poly_size
  filter_upwards [enough, eventually_tame_short j c, eventually_tame_signMeans j c, low_degrees_on_signs odd j K hD,
    eventually_ge_atTop 2] with n enough short light series hn I _ μ F few tame test
  have sizes := sizes n _ hn few
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
  have precision : (1 / n ^ K : ℝ) ≤ 1 / n ^ E :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega))
  have small (d : ℕ) : (1 / n ^ d : ℝ) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one) (by positivity)
  -- At every strength up to 1, the test on signs imitates `F`.
  have imitates {r : ℝ} (nonneg : 0 ≤ r) (weak : r ≤ 1) : ∀ᵐ S ∂μ.toMeasure,
      (∀ q, |signMeans (n ^ e) (r • S) q| ≤ 1) ∧ |limitError (n ^ e) F (r • S)| ≤ 1 / n ^ E :=
    (short I μ tame).mono fun S hS => enough I F _ few ⟨test.measurable, test.bounded⟩ <|
      (l2Norm_smul_of_nonneg nonneg S).trans_le ((mul_le_of_le_one_left (l2Norm_nonneg S) weak).trans hS)
  -- Lemma 14.9 for signs applies to it at the strength `1 / n³`, and so bounds its high terms at the strength `r`.
  let means := μ.map fun S => signMeans (n ^ e) ((1 / n ^ 3 : ℝ) • S)
  have valid : ∀ᵐ S ∂means.toMeasure, ∀ q, |S q| ≤ 1 := (Random.ae_map (by fun_prop) (.forall (by fun_prop))).2 <|
    (imitates (by positivity) (small 3)).mono fun _ => And.left
  refine ⟨signCoeff (n ^ e) (1 / n ^ 3) F, by fun_prop, fun r nonneg weak => ?_⟩
  have high : means.MeanLE (highTerms (onSums (n ^ e) F) D (r / (1 / n ^ 3))) ((n ^ 2 * r) ^ D + 1 / n ^ K) := by
    rw [show n ^ 2 * r = r / (1 / n ^ 3) / n by field_simp]
    exact series _ means _ (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
      (light I μ _ tame (Nat.pow_pos (by omega))) valid ((test.tossable_onSums _).mono (by omega)) _ (by positivity)
      ((div_le_div_of_nonneg_right weak (by positivity)).trans_eq (by field_simp))
  exact (meanLE_polynomialError test.measurable (by positivity)
    ((imitates nonneg (weak.trans (small 4))).mono fun _ => And.right) high).mono (by linarith)

end PlantedClique.Pca
