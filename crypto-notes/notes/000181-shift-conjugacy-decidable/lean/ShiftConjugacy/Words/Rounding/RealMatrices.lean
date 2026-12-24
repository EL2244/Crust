import ShiftConjugacy.Words.Rounding.Contraction
/-!
# Rounding a real matrix

To round a matrix is to multiply it by a correction that makes its coefficients integers. The correction is chosen one
degree at a time, with coefficients in [0, 1). If the matrix is congruent to I modulo t^l, the correction starts in
degree l, so it is near I however large the matrix is. This is Step 1 of the proof of Proposition 7.4.
-/
namespace ShiftConjugacy.Rounding
open PowerSeries Matrix Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The value of a real word whose letters are divisible by t^l, so that it involves only long edges. -/
abbrev LongWord (l : ℕ) (P : RealMatrix ι) : Prop := WordWith (X ^ l ∣ ·) P

theorem word_sub_one_dvd {R : Type} [CommRing R] {z : R} {P : Matrix ι ι R} (h : WordWith (z ∣ ·) P) (i j : ι) :
    z ∣ (P - 1) i j := by
  induction h with
  | one => simp
  | step _ ha _ ih =>
    rw [Matrix.sub_apply, letter_mul_apply, add_sub_right_comm]
    exact dvd_add ih (by split_ifs; exacts [Dvd.dvd.mul_right ha _, dvd_zero _])

/-- Coefficient k of the entry (i, j) of the matrix u that makes (1 + u)(1 + A) integral. -/
def digit (A : Matrix ι ι ℝ⟦X⟧) (i : ι) (k : ℕ) (j : ι) : ℝ :=
  Int.fract (-(coeff k (A i j) + ∑ m, ∑ d : Fin k, digit A i d m * coeff (k - d) (A m j)))
termination_by k
decreasing_by exact d.2

variable [Radius]

/-- The correction 1 + u that makes (1 + u)(1 + A) an integer matrix 1 + G is within r^l / (1 - r) of I. -/
theorem exists_correction {A : Matrix ι ι ℝ⟦X⟧} {l : ℕ} (hl : 1 ≤ l) (hA : ∀ i j, X ^ l ∣ A i j) :
    ∃ (G : SeriesMatrix ι) (u : Matrix ι ι ℝ⟦X⟧), G.map (dilate 1) = A + u + u * A ∧
    ∀ i j, NormLE (u i j) (r ^ l * (1 / (1 - r))) := by
  refine ⟨of fun i j => PowerSeries.mk fun k =>
      -⌊-(coeff k (A i j) + ∑ m, ∑ d : Fin k, digit A i d m * coeff (k - d) (A m j))⌋,
    of fun i j => PowerSeries.mk fun k => digit A i k j,
    Matrix.ext fun i j => PowerSeries.ext fun k => ?_, fun i j => ?_⟩
  · have low : ∀ m, coeff 0 (A m j) = 0 := fun m => X_pow_dvd_iff.1 (hA m j) 0 hl
    simp only [Matrix.map_apply, of_apply, coeff_dilate, coeff_mk, Matrix.add_apply, map_add, Matrix.mul_apply, map_sum,
      coeff_mul_range, sum_range_succ, Nat.sub_self, low, mul_zero, add_zero, one_pow, one_mul, Int.cast_neg]
    simp only [Finset.sum_range]
    rw [digit.eq_1 A i k j, Int.fract]; ring
  · have ones : NormLE (PowerSeries.mk fun _ => (1 : ℝ)) (1 / (1 - r)) := fun K => by
      simp only [coeff_mk, norm_one, one_mul]
      rw [le_div_iff₀ (sub_pos.2 Radius.lt_one), geom_sum_mul_neg]
      linarith [r_pow_pos K]
    refine ((normLE_X_pow l).mul ones).of_norm_le fun k => ?_
    rw [of_apply, coeff_mk, coeff_X_pow_mul', digit]
    split_ifs with hk
    · rw [coeff_mk, norm_one, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    · have low : ∀ m d, coeff (k - d) (A m j) = 0 := fun m d => X_pow_dvd_iff.1 (hA m j) _ (by omega)
      simp [low, X_pow_dvd_iff.1 (hA i j) k (by omega)]

theorem matrixConverges_scale_row (o : ι) {v : ℕ → Series} (hv : Converges atTop v 1) :
    MatrixConverges atTop (fun l => (diagonal fun k => if k = o then v l else 1).map (dilate 1)) 1 := fun i j => by
  simp only [Matrix.map_apply, diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact ⟨one_mem _, fun ε hε => (hv.near ε hε).mono fun l hl =>
      (normLE_dilate (θ := 1) hl (by simp)).cast (by simp) le_rfl⟩
  · rw [map_one]; exact converges_const (one_mem _)
  · rw [map_zero]; exact converges_const (zero_mem _)

/-- **Every long enough word has a rounding of determinant 1, however large the word is.** -/
theorem exists_rounding (o : ι) (n : ℕ) : ∃ l, n < l ∧ ∀ P : RealMatrix ι, LongWord l P →
    ∃ G : SeriesMatrix ι, G.det = 1 ∧ Close n (G.map (dilate 1)) P := by
  -- Take a counterexample for every large l, and correct each one.
  by_contra! h
  choose P hP far using fun l => h (l + n + 1) (by omega)
  choose G u hG small using fun l => exists_correction (Nat.le_add_left 1 _) (word_sub_one_dvd (hP l))
  have rounded (l) : (1 + G l).map (dilate 1) = (1 + u l) * P l := by
    rw [Matrix.map_add _ (map_add _), map_one_matrix, hG]; noncomm_ring
  have corrections : MatrixConverges atTop (fun l => 1 + u l) 1 := fun i j => ⟨MatrixIn.one i j, fun ε hε => by
    have pos : 0 < 1 - r := sub_pos.2 Radius.lt_one
    filter_upwards [r_pow_small (mul_pos hε pos)] with l hl
    refine (small l i j).cast (by simp) ?_
    rw [mul_one_div, div_le_iff₀ pos]
    exact (r_pow_anti (by omega)).trans hl.le⟩
  -- The determinants are integer series that tend to 1. Divide one row by them.
  have dets : Converges atTop (fun l => (1 + G l).det) 1 := ⟨one_mem _, fun ε hε =>
    (corrections.det.near ε hε).mono fun l hl => normLE_of_dilate
      (hl.cast (by rw [map_sub, ← det_dilate, rounded, det_mul, (hP l).det, mul_one, det_one, map_one]) le_rfl)⟩
  obtain ⟨v, hv, inverse⟩ := converges_inverse dets
  obtain ⟨l, inverse, near⟩ := (inverse.and (((matrixConverges_scale_row o hv).mul_one corrections).near n)).exists
  refine far l ((diagonal fun k => if k = o then v l else 1) * (1 + G l)) ?_
    ⟨_, near, by rw [Matrix.map_mul, rounded, mul_assoc]⟩
  rw [det_mul, det_diagonal, Finset.prod_ite_eq', ite_eq_left (mem_univ _), mul_comm, inverse]

/-- Close matrices have close roundings. -/
theorem roundings_close (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ m, ∀ {G' G : SeriesMatrix ι} {P' P : RealMatrix ι}, G.det = 1 → P.det = 1 →
      Close m (G'.map (dilate 1)) P' → Close m P' P → Close m (G.map (dilate 1)) P → NearOne n (G' * G⁻¹) := by
  obtain ⟨m, product⟩ := near_triple (R := ℝ) ι n
  refine ⟨m, fun {G' G P' P} detG detP ⟨H', hH', rounded'⟩ ⟨E, hE, step⟩ ⟨H, hH, rounded⟩ => nearOne_of_dilate ?_⟩
  have quotient := nonsing_inv_mul_cancel_right G G' (detG ▸ isUnit_one)
  generalize G' * G⁻¹ = D at quotient ⊢
  have detH : 1 = H.det := by simpa only [det_dilate, detG, map_one, det_mul, detP, mul_one] using congrArg det rounded
  have square : D.map (dilate 1) * H = H' * E := by
    have : D.map (dilate 1) * H * P = H' * E * P := by
      rw [mul_assoc, ← rounded, ← Matrix.map_mul, quotient, rounded', step, mul_assoc]
    simpa only [mul_nonsing_inv_cancel_right P _ (detP ▸ isUnit_one)] using congrArg (· * P⁻¹) this
  have near := product H' E H hH' hE hH
  rwa [← square, mul_assoc, mul_adjugate, ← detH, one_smul, mul_one] at near

/-- A rule for rounding long words. It fixes the integer matrices, and the roundings of two close matrices differ by a
word of weight at most η. -/
structure RoundingRule (m l : ℕ) (η : ℝ) (round : RealMatrix ι → SeriesMatrix ι) : Prop where
  integer : ∀ A : SeriesMatrix ι, round (A.map (dilate 1)) = A
  unit : ∀ {P}, LongWord l P → IsUnit (round P).det
  small : ∀ {P' P}, LongWord l P' → LongWord l P → Close m P' P → LimitOfWeight (round P' * (round P)⁻¹) η

theorem exists_roundingRule (o : ι) {η : ℝ} (hη : 0 < η) :
    ∃ (m l : ℕ) (round : RealMatrix ι → SeriesMatrix ι), m < l ∧ RoundingRule m l η round := by
  obtain ⟨n, light⟩ := small_word o hη
  obtain ⟨m, close⟩ := roundings_close ι n
  obtain ⟨l, hl, rounding⟩ := exists_rounding o m
  have choice (P : RealMatrix ι) : ∃ G : SeriesMatrix ι, (∀ A : SeriesMatrix ι, A.map (dilate 1) = P → G = A) ∧
      (LongWord l P → G.det = 1 ∧ Close m (G.map (dilate 1)) P) := by
    by_cases integer : ∃ A : SeriesMatrix ι, A.map (dilate 1) = P
    · obtain ⟨A, rfl⟩ := integer
      exact ⟨A, fun B h => Matrix.map_injective dilate_injective h.symm, fun hP =>
        ⟨dilate_injective (by rw [← det_dilate, hP.det, map_one]), .refl m _⟩⟩
    by_cases long : LongWord l P
    · exact (rounding P long).imp fun G hG => ⟨fun A h => absurd ⟨A, h⟩ integer, fun _ => hG⟩
    · exact ⟨1, fun A h => absurd ⟨A, h⟩ integer, fun h => absurd h long⟩
  choose round fixes rounds using choice
  have unit {P} (hP : LongWord l P) : IsUnit (round P).det := (rounds P hP).1 ▸ isUnit_one
  refine ⟨m, l, round, hl, fun A => fixes _ A rfl, unit, fun {P' P} hP' hP step => ?_⟩
  obtain ⟨one, rounded⟩ := rounds P hP
  obtain ⟨one', rounded'⟩ := rounds P' hP'
  refine light _ ?_ (close one hP.det rounded' step rounded)
  have := congrArg det (nonsing_inv_mul_cancel_right _ (round P') (unit hP))
  rwa [det_mul, one, one', mul_one] at this

end
end ShiftConjugacy.Rounding
