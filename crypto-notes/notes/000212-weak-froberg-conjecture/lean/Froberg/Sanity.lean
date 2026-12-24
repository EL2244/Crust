import Froberg.Quadrics
import Froberg.PolynomialSystems
import Froberg.Examples.Coefficients
import Froberg.Examples.PowersOfVariables
/-!
# Tests of the definitions

A lower bound would say little if the predicted series were secretly zero, or if the Hilbert series were too
large. The theorems of this file rule out both. Nothing else depends on them.
-/
namespace Froberg.Sanity
open Module MvPolynomial Examples

variable (F : Type*) [Field F] (n : ℕ)

/-- The series K is a true quotient, whose denominator is (1 - z)^n. -/
theorem regularSeries_mul_denominator {m : ℕ} (d : Fin m → ℕ) :
    regularSeries n d * (1 - z) ^ n = ∏ i, (1 - z ^ d i) := by
  rw [regularSeries, mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel _ (by simp), one_pow, mul_one]

/-- So is the Boolean series, whose denominator is (1 + z^d)^m. -/
theorem booleanSeries_mul_denominator (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    booleanSeries n m d * (1 + z ^ d) ^ m = (1 + z) ^ n := by
  rw [booleanSeries, mul_assoc, ← mul_pow, mul_comm _ (1 + z ^ d), one_add_mul_inv hd, one_pow, mul_one]

/-- A quotient that vanishes in one degree vanishes in all later ones, so truncation does not change its series. -/
theorem truncation_hilbertSeries {m : ℕ} (f : Fin m → Poly F n) :
    truncation (hilbertSeries (Poly.forms F n) f) = hilbertSeries (Poly.forms F n) f := by
  refine PowerSeries.ext fun e => ?_
  by_cases! pos : ∀ i ≤ e, 0 < PowerSeries.coeff i (hilbertSeries (Poly.forms F n) f)
  · exact coeff_truncation_of_pos pos
  obtain ⟨i, hi, zero⟩ := pos
  rw [coeff_truncation_of_nonpos hi zero, hilbertSeries, PowerSeries.coeff_mk, eq_comm, Nat.cast_eq_zero,
    dimModulo_eq_zero_iff]
  rw [hilbertSeries, PowerSeries.coeff_mk] at zero
  induction hi with
  | refl => exact dimModulo_eq_zero_iff.1 (Nat.cast_eq_zero.1 (zero.antisymm (Nat.cast_nonneg _)))
  | step _ ih => exact Poly.generates.spans _ _ fun j p hp => (Ideal.span (Set.range f)).mul_mem_left (X j) (ih hp)

/-- Theorem 1.1 is sharp for m ≤ n: the powers x₁^d₁, …, xₘ^dₘ leave exactly what is predicted. -/
theorem powers_of_variables {m : ℕ} (h : m ≤ n) (d : Fin m → ℕ) :
    hilbertSeries (Poly.forms F n) (fun i => X (i.castLE h) ^ d i) = truncation (regularSeries n d) := by
  have regular : hilbertSeries (Poly.forms F n) (fun i => X (i.castLE h) ^ d i) = regularSeries n d :=
    (hilbertSeries_powers _ d).trans (series_standardMonomials d (Fin.castLE_injective h) _)
  rw [← regular, truncation_hilbertSeries]

/-- The normalized series of matrices of size one is the ordinary Hilbert series. -/
theorem matrices_of_size_one {m : ℕ} (f : Fin m → Poly F n) :
    normalizedSeries (Poly.forms F n) (fun i => (f i • 1 : Matrix (Fin 1) (Fin 1) (Poly F n))) =
      hilbertSeries (Poly.forms F n) f :=
  normalizedSeries_size_one f

/-- For matrices of any size, the normalized series times the size is the series of the cokernel. -/
theorem series_mul_size {R α : Type*} [CommRing R] [Algebra F R] {forms : ℕ → Submodule F R} {d : α → ℕ}
    (A : CommutingTuple forms d) (e : ℕ) : PowerSeries.coeff e A.series * A.size =
      dimModulo (.pi Set.univ fun _ => forms e) (.span F {w | ∃ i v, (A.matrix i).mulVec v = w}) := by
  rw [CommutingTuple.series, normalizedSeries, PowerSeries.coeff_mk, Fintype.card_fin,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 A.size_pos.ne')]

/-- Theorem 1.2 needs matrices that commute. Two linear forms in three variables should leave one dimension in
degree 2, but these two matrices of linear forms leave nothing. -/
theorem commuting_is_needed :
    let Y : Fin 2 → Matrix (Fin 2) (Fin 2) (Poly F 3) := ![!![X 0, X 1; 0, X 0], !![X 2, 0; X 1, X 2]]
    (∀ i a b, Y i a b ∈ Poly.forms F 3 1) ∧ PowerSeries.coeff 2 (normalizedSeries (Poly.forms F 3) Y) = 0 ∧
      PowerSeries.coeff 2 (truncation (regularSeries 3 fun _ : Fin 2 => 1)) = 1 := by
  intro Y
  refine ⟨fun i a b => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | exact isHomogeneous_X F _ | exact zero_mem _
  · rw [normalizedSeries, PowerSeries.coeff_mk, div_eq_zero_iff, Nat.cast_eq_zero]
    set N := Submodule.span F {w | ∃ i v, (Y i).mulVec v = w}
    have reach (p q r s : Poly F 3) : ![X 0 * p + X 1 * q + X 2 * r, X 0 * q + X 1 * r + X 2 * s] ∈ N := by
      convert N.add_mem (Submodule.subset_span ⟨0, ![p, q], rfl⟩) (Submodule.subset_span ⟨1, ![r, s], rfl⟩) using 1
      ext1 a
      fin_cases a <;> simp [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_assoc, mul_comm]
    have top {w} (p q r s : Poly F 3) (h : X 0 * p + X 1 * q + X 2 * r = w) (h' : X 0 * q + X 1 * r + X 2 * s = 0) :
        Pi.single 0 w ∈ N := by
      convert reach p q r s using 1
      ext1 a
      fin_cases a <;> simp [h, h']
    have bottom {w} (p q r s : Poly F 3) (h : X 0 * p + X 1 * q + X 2 * r = 0) (h' : X 0 * q + X 1 * r + X 2 * s = w) :
        Pi.single 1 w ∈ N := by
      convert reach p q r s using 1
      ext1 a
      fin_cases a <;> simp [h, h']
    refine .inl ((dimModulo_eq_zero_iff (V := vectors (Fin 2) (Poly.forms F 3 2))).2 (vectors_le fun k => ?_))
    refine Poly.generates.spans 1 (N.comap (.single F (fun _ => Poly F 3) k)) fun j => ?_
    refine Poly.generates.spans 0 (N.comap (.single F (fun _ => Poly F 3) k ∘ₗ .mulLeft F (X j))) fun l c _ => ?_
    change Pi.single k (X j * (X l * c)) ∈ N
    match k, j, l with
    | 0, 0, l => exact top (X l * c) 0 0 0 (by ring) (by ring)
    | 0, 1, 0 => exact top (X 1 * c) 0 0 0 (by ring) (by ring)
    | 0, 2, 0 => exact top (X 2 * c) 0 0 0 (by ring) (by ring)
    | 0, 1, 1 => exact top (X 2 * c) (X 1 * c) (-X 0 * c) 0 (by ring) (by ring)
    | 0, 1, 2 | 0, 2, 1 => exact top 0 (X 2 * c) 0 (-X 0 * c) (by ring) (by ring)
    | 0, 2, 2 => exact top 0 0 (X 2 * c) (-X 1 * c) (by ring) (by ring)
    | 1, 2, l => exact bottom 0 0 0 (X l * c) (by ring) (by ring)
    | 1, 0, 2 => exact bottom 0 0 0 (X 0 * c) (by ring) (by ring)
    | 1, 1, 2 => exact bottom 0 0 0 (X 1 * c) (by ring) (by ring)
    | 1, 0, 0 => exact bottom (-X 1 * c) (X 0 * c) 0 0 (by ring) (by ring)
    | 1, 0, 1 | 1, 1, 0 => exact bottom (-X 2 * c) 0 (X 0 * c) 0 (by ring) (by ring)
    | 1, 1, 1 => exact bottom 0 (-X 2 * c) (X 1 * c) (X 0 * c) (by ring) (by ring)
  · have count : ∀ e ≤ 2, alternatingCount 3 2 1 e = 1 := by
      simp only [alternatingCount, Nat.multichoose_eq]
      decide +kernel
    rw [coeff_truncation_of_pos fun e he => by rw [coeff_regularSeries, count e he]; simp,
      coeff_regularSeries, count 2 le_rfl, Int.cast_one]

/-- The prediction satisfies the inequality of Proposition 6.8 with equality. -/
theorem product_rule_for_prediction {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) :
    let K := (1 + z) ^ n * ∏ i, (1 - z ^ d i)
    let G := ∑ i, (d i : ℝ) • (z ^ (d i - 1) * (1 - z ^ d i)⁻¹)
    (n : ℝ) • K = (1 + z) * (d⁄dz K + G * K) :=
  (differentiate_prediction hd).symm.trans (differentiate_apply _)

/-- With no equations, the Hilbert series records the dimensions of the components. -/
theorem coeff_hilbertSeries_nil {R : Type*} [CommRing R] [Algebra F R] (forms : ℕ → Submodule F R)
    [ConnectedGrading forms] (e : ℕ) : PowerSeries.coeff e (hilbertSeries forms ![]) = finrank F (forms e) := by
  rw [hilbertSeries, PowerSeries.coeff_mk, dimModulo_eq_finrank fun p _ hp => by simpa [Set.range_eq_empty] using hp]

/-- The Hilbert series of S is 1 / (1 - z)^n. -/
theorem hilbertSeries_poly : hilbertSeries (Poly.forms F n) ![] = (1 - z)⁻¹ ^ n :=
  PowerSeries.ext fun e => by rw [coeff_hilbertSeries_nil, Poly.finrank_forms, coeff_inv_one_sub_pow]

/-- The Hilbert series of Rₙ is (1 + z)^n. -/
theorem hilbertSeries_modSquares : hilbertSeries (ModSquares.forms F n) ![] = (1 + z) ^ n :=
  PowerSeries.ext fun e => by rw [coeff_hilbertSeries_nil, ModSquares.finrank_forms, coeff_one_add_z_pow]

/-- The first part of Corollary 4.1 is sharp: for n quadratic equations it gives the n + 1 of `EasySystem`. -/
theorem firstNonpositive_squares : firstNonpositive (regularSeries n fun _ : Fin n => 2) = n + 1 := by
  have cancel : (1 - z ^ 2) * (1 - z)⁻¹ = 1 + z := by
    have := one_sub_mul_inv le_rfl
    rw [pow_one] at this
    linear_combination (1 + z) * this
  rw [regularSeries, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, cancel, ← Nat.cast_succ]
  refine firstNonpositive_eq (fun i hi => ?_) ?_ <;> rw [coeff_one_add_z_pow]
  exacts [Nat.cast_pos.2 (Nat.choose_pos (Nat.le_of_lt_succ hi)), by simp]

variable {F n} {m : ℕ} (g : Fin m → Poly F n) (D : ℕ)

/-- The rows of the Macaulay matrix in degree `e`: the products of the forms with monomials. -/
noncomputable def macaulayRows (d : Fin m → ℕ) (f : Fin m → Poly F n) (e : ℕ) : Submodule F (Poly F n) :=
  .span F {q | ∃ (i : Fin m) (μ : Fin n →₀ ℕ), μ.degree + d i = e ∧ monomial μ 1 * f i = q}

/-- They span the part of degree `D` of the ideal. -/
theorem forms_inf_ideal {d : Fin m → ℕ} (hg : ∀ i, IsHomogeneous (g i) (d i)) :
    Poly.forms F n D ⊓ (Ideal.span (Set.range g)).restrictScalars F = macaulayRows d g D := by
  refine le_antisymm (fun p hp => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show p ∈ Ideal.span (Set.range g) from hp.2)
    rw [← DirectSum.decompose_of_mem_same (Poly.forms F n) (show p ∈ Poly.forms F n D from hp.1), ← hc,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine sum_mem fun i _ => ?_
    rw [DirectSum.coe_decompose_mul_of_right_mem (Poly.forms F n) D (hg i)]
    split_ifs with h
    · exact Poly.forms_le (E := (macaulayRows d g D).comap (.mulRight F (g i)))
        (fun μ hμ => Submodule.subset_span ⟨i, μ, by omega, rfl⟩) (SetLike.coe_mem _)
    · exact zero_mem _
  · rintro _ ⟨i, μ, h, rfl⟩
    exact ⟨h ▸ (isHomogeneous_monomial 1 rfl).mul (hg i), Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩

/-- What Theorem 1.1 bounds is the number of monomials minus the rank of the Macaulay matrix. -/
theorem hilbertSeries_add_rank {d : Fin m → ℕ} (hg : ∀ i, IsHomogeneous (g i) (d i)) :
    PowerSeries.coeff D (hilbertSeries (Poly.forms F n) g) + finrank F (macaulayRows d g D) =
      (n + D - 1).choose D := by
  have := dimModulo_add_finrank_inf (Poly.forms F n D) ((Ideal.span (Set.range g)).restrictScalars F)
  rw [forms_inf_ideal g D hg, Poly.finrank_forms, Nat.multichoose_eq] at this
  rw [hilbertSeries, PowerSeries.coeff_mk]
  exact_mod_cast this

/-- With the field equations appended, the degree of regularity is that of the parts of highest degree in Rₙ. -/
theorem degreeOfRegularity_boolean : degreeOfRegularity (Fin.append g fun j => X j ^ 2 - X j) =
    ⨅ (e : ℕ) (_ : ∀ a ∈ ModSquares.forms F n e,
      a ∈ Ideal.span (Set.range fun i => ModSquares.mk F n (topPart (g i)))), (e : ℕ∞) := by
  refine iInf_congr fun e => iInf_congr_Prop ⟨vanishes_modSquares, fun vanishes p hp => ?_⟩ fun _ => rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (vanishes _ ⟨p, hp, rfl⟩)
  choose b hb using fun i => ModSquares.mk_surjective (c i)
  have squares : p - ∑ i, b i * topPart (g i) ∈ Ideal.span (Set.range fun j => (X j : Poly F n) ^ 2) :=
    ModSquares.mk_eq_zero.1 (by simpa [hb, sub_eq_zero] using hc.symm)
  rw [← sub_add_cancel p (∑ i, b i * topPart (g i))]
  refine add_mem (Ideal.span_mono (Set.range_subset_iff.2 fun j => Set.mem_range.2 ⟨.natAdd m j, ?_⟩) squares)
    (sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨.castAdd n i, ?_⟩))
  · simp only [Fin.append_right, topPart_X_sq_sub j (totalDegree_X_le j)]
  · simp only [Fin.append_left]

/-- The second part of Corollary 4.1 is sharp for the equation x₁x₂ = 0 in two variables. -/
theorem one_product : firstNonpositive (booleanSeries 2 1 2) = 2 ∧
    degreeOfRegularity (Fin.append ![(X 0 * X 1 : Poly (ZMod 2) 2)] fun j => X j ^ 2 - X j) = 2 := by
  have predicted : firstNonpositive (booleanSeries 2 1 2) = 2 :=
    firstNonpositive_eq (e := 2) (fun i hi => by interval_cases i <;> simp [coeff_booleanSeries, booleanCount])
      (by simp [coeff_booleanSeries, booleanCount])
  have form : IsHomogeneous (X 0 * X 1 : Poly (ZMod 2) 2) 2 := (isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)
  have nonzero : (X 0 * X 1 : Poly (ZMod 2) 2) ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  refine ⟨predicted, le_antisymm ?_ (predicted.ge.trans (boolean_regularity_bound 2 1 _ le_rfl
    (Fin.forall_fin_one.2 (form.totalDegree nonzero))))⟩
  rw [degreeOfRegularity_boolean]
  refine iInf₂_le (α := ℕ∞) 2 (ModSquares.forms_le (E := (Ideal.span _).restrictScalars _) fun T hT => ?_)
  have top := topPart_sub (l := 0) form nonzero (by simp)
  rw [sub_zero] at top
  rw [Finset.eq_univ_of_card T (by simpa using hT)]
  exact Ideal.subset_span ⟨0, by simp [top, ModSquares.mono, ModSquares.var]⟩

/-- The rows of the XL matrix have degree at most D. -/
theorem xlRows_le : xlRows g D ≤ restrictTotalDegree (Fin n) F D := Submodule.span_le.2 <| by
  rintro _ ⟨i, μ, h, rfl⟩
  have := (isHomogeneous_monomial (d := μ) (1 : F) rfl).totalDegree_le
  exact (mem_restrictTotalDegree ..).2 ((totalDegree_mul _ _).trans (by omega))

/-- What Corollary 4.3 bounds is the number of columns of the XL matrix minus its rank. -/
theorem xl_corank_add_rank :
    dimModulo (restrictTotalDegree (Fin n) F D) (xlRows g D) + finrank F (xlRows g D) = (n + D).choose D := by
  have := dimModulo_add_finrank_inf (restrictTotalDegree (Fin n) F D) (xlRows g D)
  rwa [inf_eq_right.2 (xlRows_le g D), finrank_restrictTotalDegree, Fintype.card_fin] at this

/-- The XL matrix leaves exactly what the homogenized equations leave. -/
theorem hilbertSeries_homogenize :
    PowerSeries.coeff D (hilbertSeries (Poly.forms F (n + 1)) fun i => homogenize (totalDegree (g i)) (g i)) =
      dimModulo (restrictTotalDegree (Fin n) F D) (xlRows g D) := by
  refine le_antisymm (hilbertSeries_homogenize_le g) ?_
  rw [hilbertSeries, PowerSeries.coeff_mk, Nat.cast_le]
  refine dimModulo_le_of_map (dehomogenize (F := F) (n := n)).toLinearMap (fun v hv member => ?_) fun E _ h p hp => ?_
  · refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      ((forms_inf_ideal _ D fun i => homogenize_isHomogeneous (g i)).le ⟨hv, member⟩))
    rintro _ ⟨i, μ, fits, rfl⟩
    obtain ⟨q, hq, same⟩ := forms_le_map_homogenize (isHomogeneous_monomial (d := μ) (1 : F) rfl)
    have hq := (mem_restrictTotalDegree ..).1 hq
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, ← same, dehomogenize_homogenize hq,
      dehomogenize_homogenize le_rfl, q.as_sum, Finset.sum_mul]
    refine sum_mem fun ν hν => ?_
    have scale (c : F) : (monomial ν c : Poly F n) = c • monomial ν 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [scale, smul_mul_assoc]
    have : ν.degree ≤ totalDegree q := le_totalDegree hν
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ν, by omega, rfl⟩)
  · rw [← dehomogenize_homogenize ((mem_restrictTotalDegree ..).1 hp)]
    exact h _ (homogenize_isHomogeneous p)

/-- Corollary 4.3 is sharp for m ≤ n, again by the powers of the variables. -/
theorem xl_powers_of_variables (h : m ≤ n) (d : Fin m → ℕ) :
    (dimModulo (restrictTotalDegree (Fin n) F D) (xlRows (fun i => X (i.castLE h) ^ d i) D) : ℝ) =
      PowerSeries.coeff D (truncation (regularSeries (n + 1) d)) := by
  have power (j : Fin n) (k : ℕ) :
      homogenize (totalDegree (X j ^ k : Poly F n)) (X j ^ k : Poly F n) = X j.succ ^ k := by
    rw [totalDegree_X_pow, homogenize_apply, Finset.sum_eq_single_of_mem k (by simp) fun l _ ne => by
      rw [homogeneousComponent_of_mem (isHomogeneous_X_pow j k), ite_eq_right ne, map_zero, mul_zero],
      homogeneousComponent_of_mem (isHomogeneous_X_pow j k)]
    simp
  have regular : hilbertSeries (Poly.forms F (n + 1)) (fun i => X (i.castLE h).succ ^ d i) = regularSeries (n + 1) d :=
    (hilbertSeries_powers _ d).trans
      (series_standardMonomials d ((Fin.succ_injective n).comp (Fin.castLE_injective h)) _)
  rw [← hilbertSeries_homogenize, ← regular, truncation_hilbertSeries]
  simp only [power]

end Froberg.Sanity
