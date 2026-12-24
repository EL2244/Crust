import AaronsonAmbainis.Basics.Uniform
import AaronsonAmbainis.Certificates
import AaronsonAmbainis.Concentration.Variance
import AaronsonAmbainis.Statements.Conjecture
import AaronsonAmbainis.Statements.Introduction
import Shared.Probability.Concentration.Chebyshev

/-!
# The Aaronson–Ambainis conjecture

Section 6.3. A bounded polynomial has a certificate of size `L = O(d²)`. The variance inequality bounds `V^(3/2)` by `O(L)`
times a sum of influences, with coefficients that add up to at most `L`. So one of the influences is large.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Function
open ProductSpace (uniform)

/-! ## Product spaces -/

/-- Lemma 4.2, with `π² / 2` rounded up. -/
theorem DegreeAtMost.exists_certificate {Ω : ProductSpace} {f : Ω → ℝ} {d : ℕ} (degree : DegreeAtMost d f)
    (bounded : ∀ x, f x ∈ Set.Icc 0 1) : ∃ W, IsCertificate f W (5 * d ^ 2) := by
  obtain ⟨W, h⟩ := certificate_from_degree Ω f d degree bounded
  have pi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  exact ⟨W, ⟨h.nonneg, fun x => (h.sum_le x).trans (by nlinarith [sq_nonneg (d : ℝ)])⟩, h.change_le⟩

/-- The `L₁` bound, on every product space. -/
theorem DegreeAtMost.exists_large_meanChange {Ω : ProductSpace} {f : Ω → ℝ} {d : ℕ} (degree : DegreeAtMost d f) (hd : 1 ≤ d)
    (bounded : ∀ x, f x ∈ Set.Icc 0 1) (hV : 0 < Ω.law.variance f) :
    ∃ i, Ω.law.variance f ^ (3 / 2 : ℝ) / (2700 * d ^ 4) ≤ meanChange f i := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨W, certificate⟩ := degree.exists_certificate bounded
  have variance := variance_inequality Ω f W _ (by positivity) certificate
  obtain none | some := (univ : Finset Ω.Coord).eq_empty_or_nonempty
  · exact absurd (by simpa [none] using variance) (Real.rpow_pos_of_pos hV (3 / 2)).not_ge
  obtain ⟨i, -, largest⟩ := exists_max_image univ (meanChange f) some
  refine ⟨i, (div_le_iff₀ (by positivity)).2 (variance.trans ?_)⟩
  calc 108 * (5 * d ^ 2) * ∑ j, expectedWeight W j * meanChange f j
      ≤ 108 * (5 * d ^ 2) * ∑ j, expectedWeight W j * meanChange f i := by
        gcongr with j hj
        exacts [Law.ex_nonneg _ _ (certificate.nonneg · j), largest j hj]
    _ ≤ 108 * (5 * d ^ 2) * (5 * d ^ 2 * meanChange f i) := by
        rw [← sum_mul]
        gcongr
        exacts [meanChange_nonneg f i, certificate.sum_expectedWeight_le]
    _ = _ := by ring

/-- The first bound of Theorem 1.2 is at most the square of the second, so it follows by the Cauchy–Schwarz inequality. -/
theorem first_bound_le_sq {V : ℝ} (hV : 0 < V) {d : ℕ} (hd : 1 ≤ d) :
    V ^ 3 / (2 ^ 21 * d ^ 8) ≤ (V ^ (3 / 2 : ℝ) / (1350 * d ^ 4)) ^ 2 :=
  calc V ^ 3 / (2 ^ 21 * d ^ 8)
      ≤ V ^ 3 / (1350 ^ 2 * d ^ 8) := by gcongr _ / (?_ * _); norm_num
    _ = _ := by
        rw [Real.rpow_div_two_eq_sqrt _ hV.le, Real.rpow_ofNat, div_pow, pow_right_comm, Real.sq_sqrt hV.le]
        ring

/-- **Remark 6.3:** an influential coordinate, on every product space. -/
theorem influential_coordinate : InfluentialCoordinate := by
  intro Ω f d V hd degree bounded variance hV
  obtain ⟨i, large⟩ := degree.exists_large_meanChange hd bounded (variance ▸ hV)
  rw [variance] at large
  refine ⟨i, ?_, large⟩
  calc V ^ 3 / (2 ^ 23 * d ^ 8)
      ≤ (V ^ (3 / 2 : ℝ) / (2700 * d ^ 4)) ^ 2 := by linear_combination first_bound_le_sq hV hd / 4
    _ ≤ meanChange f i ^ 2 := pow_le_pow_left₀ (by positivity) large 2
    _ ≤ meanSquareChange f i :=
        (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun x => (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun v => sq_abs _))

/-! ## Uniform bits -/

variable {n : ℕ}

/-- Drawing a bit again flips it half of the time. -/
theorem meanChange_bit (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    meanChange (Ω := uniform (Fin n) Bool) f i = bitInfluenceL1 f i / 2 := by
  rw [meanChange, law_uniform, bitInfluenceL1, ← Law.ex_div_const]
  refine Law.ex_congr _ fun x => (ex_unif_bool _).trans ?_
  have same : update x i (x i) = x := update_eq_self i x
  cases h : x i <;> rw [h] at same <;> simp [same]

/-- **Theorem 1.2.** -/
theorem influential_variable : InfluentialVariable := by
  intro n d f V hd degree bounded variance hV
  obtain ⟨i, -, hi⟩ := influential_coordinate (uniform (Fin n) Bool) f d V hd (.of_polynomial degree) bounded
    (by rwa [law_uniform]) hV
  have large : V ^ (3 / 2 : ℝ) / (1350 * d ^ 4) ≤ bitInfluenceL1 f i := by
    rw [meanChange_bit] at hi
    linear_combination 2 * hi
  refine ⟨i, ?_, large⟩
  calc V ^ 3 / (2 ^ 21 * d ^ 8)
      ≤ (V ^ (3 / 2 : ℝ) / (1350 * d ^ 4)) ^ 2 := first_bound_le_sq hV hd
    _ ≤ bitInfluenceL1 f i ^ 2 := pow_le_pow_left₀ (by positivity) large 2
    _ ≤ bitInfluence f i := (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun x => sq_abs _)

/-! ## The conjecture as posed -/

theorem booleanCube_eq_image : booleanCube n = univ.image cubePoint := by
  have bits : ({0, 1} : Finset ℝ) = univ.image fun b : Bool => if b then 1 else 0 := by simp [pair_comm]
  rw [booleanCube, bits, Fintype.piFinset_image, Fintype.piFinset_univ]
  rfl

theorem expect_booleanCube (φ : (Fin n → ℝ) → ℝ) :
    (booleanCube n).expect φ = (unif (Fin n → Bool)).ex fun x => φ (cubePoint x) := by
  have injective : Injective (cubePoint : (Fin n → Bool) → Fin n → ℝ) :=
    Injective.comp_left (g := fun b : Bool => if b then 1 else 0) (by simp [Injective])
  rw [booleanCube_eq_image, expect_image injective.injOn, Fintype.expect_eq_sum_div_card, ex_unif]

theorem cubePoint_flip (x : Fin n → Bool) (i : Fin n) :
    update (cubePoint x) i (1 - cubePoint x i : ℝ) = cubePoint (update x i (!x i)) := by
  funext j
  obtain rfl | other := eq_or_ne j i
  · cases h : x j <;> simp [cubePoint, h]
  · simp [cubePoint, other]

/-- **The Aaronson–Ambainis conjecture.** The exponent 14 absorbs the constant, since the variance is at most `1 / 4`. -/
theorem aaronson_ambainis_conjecture : AaronsonAmbainisConjecture := by
  refine ⟨14, fun n d p ε hd degree range hε large => ?_⟩
  simp only [expect_booleanCube, cubePoint_flip] at large ⊢
  let f (x : Fin n → Bool) := p.eval (cubePoint x)
  replace large : ε ≤ (unif (Fin n → Bool)).variance f := large
  have bounded (x) : f x ∈ Set.Icc 0 1 := range _ (by simp [booleanCube_eq_image])
  obtain ⟨i, hi, -⟩ := influential_variable n d f _ hd ⟨p, degree, fun _ => rfl⟩ bounded rfl (hε.trans_le large)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have small : ε ≤ 1 / 4 := large.trans ((Law.variance_le_of_bounded _ f fun x _ => bounded x).trans_eq (by norm_num))
  refine ⟨i, le_trans ?_ hi⟩
  have absorbed : ε ^ 11 ≤ 1 / 2 ^ 21 := (pow_le_pow_left₀ hε.le small 11).trans (by norm_num)
  calc (ε / d) ^ 14 = ε ^ 3 * ε ^ 11 / d ^ 14 := by ring
    _ ≤ (unif (Fin n → Bool)).variance f ^ 3 * (1 / 2 ^ 21) / d ^ 8 := by
        have := Law.variance_nonneg (unif (Fin n → Bool)) f
        gcongr
        norm_num
    _ = _ := by ring

end AaronsonAmbainis
