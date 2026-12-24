import ShiftConjugacy.Words.Rounding.SmallWords
/-!
# The contraction t ↦ θt

With real coefficients allowed, the substitution t ↦ θt contracts a word to I as θ goes from 1 to 0. It does not
increase norms, and it depends continuously on θ. This is Step 2 of the proof of Proposition 7.4.
-/
namespace ShiftConjugacy.Rounding
open PowerSeries Matrix Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Series} {θ a : ℝ}

/-- A matrix of real power series. -/
abbrev RealMatrix (ι : Type) := Matrix ι ι ℝ⟦X⟧

/-- The real series x(θ t). -/
def dilate (θ : ℝ) : Series →+* ℝ⟦X⟧ := (rescale θ).comp (PowerSeries.map (Int.castRingHom ℝ))

theorem coeff_dilate (θ : ℝ) (x : Series) (k : ℕ) : coeff k (dilate θ x) = θ ^ k * ((coeff k x : ℤ) : ℝ) := by
  simp [dilate]

theorem dilate_injective : Function.Injective (dilate 1) := fun x y h => PowerSeries.ext fun k => by
  simpa [coeff_dilate] using congrArg (coeff k) h

theorem dvd_dilate {n : ℕ} (h : X ^ n ∣ x) (θ : ℝ) : X ^ n ∣ dilate θ x :=
  X_pow_dvd_iff.2 fun k hk => by simp [coeff_dilate, X_pow_dvd_iff.1 h k hk]

theorem dilate_zero (h : constantCoeff x = 0) : dilate 0 x = 0 := PowerSeries.ext fun k => by
  rw [coeff_dilate]; cases k <;> simp [h]

theorem det_dilate (A : SeriesMatrix ι) : (A.map (dilate θ)).det = dilate θ A.det := (RingHom.map_det _ _).symm

variable [Radius]

theorem normLE_dilate (h : NormLE x a) (hθ : θ ∈ Set.Icc 0 1) : NormLE (dilate θ x) a := h.of_norm_le fun k => by
  rw [coeff_dilate, norm_mul, Int.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ.1 k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hθ.1 hθ.2)

theorem normLE_of_dilate (h : NormLE (dilate 1 x) a) : NormLE x a := h.of_norm_le fun k => by
  rw [coeff_dilate, one_pow, one_mul, Int.norm_cast_real]

theorem nearOne_of_dilate {n : ℕ} {A : SeriesMatrix ι} (h : NearOne n (A.map (dilate 1))) : NearOne n A := fun i j =>
  normLE_of_dilate ((h i j).cast (by rw [map_sub, ← map_one_matrix (dilate 1)]; rfl) le_rfl)

theorem converges_dilate_polys (h : x ∈ polys) (θ : ℝ) : Converges (𝓝 θ) (fun θ' => dilate θ' x) (dilate θ x) := by
  refine polys_induction (p := fun x => Converges (𝓝 θ) (fun θ' => dilate θ' x) (dilate θ x)) ?_
    (fun x a k _ ih => ?_) h
  · simp only [map_zero]; exact converges_const (zero_mem _)
  have e : ∀ θ : ℝ, dilate θ (C a * X ^ k) = C (θ ^ k * a) * X ^ k := fun θ => PowerSeries.ext fun n => by
    rw [coeff_dilate, coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs with h <;> simp [h]
  simp only [map_add, e]
  refine ih.add (Converges.mul ⟨C_mem_𝒪 _, fun ε hε => ?_⟩ (converges_const (pow_mem X_mem_𝒪 k)))
  have : Tendsto (fun θ : ℝ => θ ^ k * a) (𝓝 θ) (𝓝 (θ ^ k * a)) := (tendsto_id.pow k).mul tendsto_const_nhds
  filter_upwards [Metric.tendsto_nhds.1 this ε hε] with θ' h
  rw [dist_eq_norm] at h
  exact (normLE_C _).cast (map_sub _ _ _).symm h.le

/-- The series x(θt) is continuous in θ, because it is uniformly near a polynomial. -/
theorem converges_dilate (h : x ∈ 𝒪) (hθ : θ ∈ Set.Icc 0 1) :
    Converges (𝓝[Set.Icc 0 1] θ) (fun θ' => dilate θ' x) (dilate θ x) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(normLE_dilate ha hθ).mem, fun ε hε => ?_⟩
  have pos : 0 < ε / 3 := by linarith
  obtain ⟨K, tail⟩ := (ha.tail pos).exists
  filter_upwards [((converges_dilate_polys (truncate_mem_polys K x) θ).near _ pos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with θ' head hθ'
  exact ((head.add (normLE_dilate tail hθ')).sub (normLE_dilate tail hθ)).cast
    (by simp only [map_sub]; ring) (by linarith)

/-! ## Neighbouring nodes of the grid -/

/-- The two matrices differ by a left factor within r^n of the identity. -/
def Close (n : ℕ) (P' P : RealMatrix ι) : Prop := ∃ E, NearOne n E ∧ P' = E * P

theorem Close.refl (n : ℕ) (P : RealMatrix ι) : Close n P P := ⟨1, near_one n, (one_mul _).symm⟩

/-- A small change of θ leads to a close matrix. -/
theorem close_dilate {A : SeriesMatrix ι} (h : Word 𝒪 A) (hθ : θ ∈ Set.Icc 0 1) (m : ℕ) :
    ∀ᶠ θ' in 𝓝[Set.Icc 0 1] θ, Close m (A.map (dilate θ')) (A.map (dilate θ)) := by
  have continuous : MatrixConverges (𝓝[Set.Icc 0 1] θ) (fun θ' => A.map (dilate θ')) (A.map (dilate θ)) :=
    fun i j => converges_dilate (h.matrixIn i j) hθ
  have quotient := continuous.mul
    (matrixConverges_const (A := A⁻¹.map (dilate θ)) fun i j => (converges_dilate (h.inv.matrixIn i j) hθ).mem)
  rw [← Matrix.map_mul, h.mul_inv, map_one_matrix] at quotient
  exact (quotient.near m).mono fun θ' near =>
    ⟨_, near, by rw [mul_assoc, ← Matrix.map_mul, h.inv_mul, map_one_matrix, mul_one]⟩

/-- So does one more small letter. -/
theorem close_letter (i j : ι) (A : SeriesMatrix ι) {m : ℕ} (h : NormLE x (r ^ m)) (hθ : θ ∈ Set.Icc 0 1) :
    Close m ((𝐞 i j x * A).map (dilate θ)) (A.map (dilate θ)) := by
  refine ⟨_, fun a b => ?_, Matrix.map_mul⟩
  rw [letter_map, letter_apply, Matrix.one_apply, add_sub_cancel_left]
  split_ifs; exacts [normLE_dilate h hθ, normLE_zero h.nonneg]

end
end ShiftConjugacy.Rounding
