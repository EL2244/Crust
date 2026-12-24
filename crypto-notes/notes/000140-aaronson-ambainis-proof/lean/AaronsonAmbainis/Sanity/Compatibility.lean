import AaronsonAmbainis.Compatibility.Fourier

/-!
# Tests of the hypotheses of polynomial compatibility

The hypotheses can be met by a polynomial that has zeros, and the bound on the influences cannot be left out. The examples
are stated in Fourier terms. `HasSmallInfluences.isUnitPolynomial` and `HasSmallInfluences.influence_le` carry them over to
the terms of Proposition 9.3.
-/

noncomputable section
namespace AaronsonAmbainis.Sanity
open Finset Compatibility MeasureTheory

/-- A distribution that is concentrated on one function. -/
theorem hasSmallInfluences_dirac {n d : ℕ} {δ : ℝ} {f : (Fin n → Bool) → ℂ} (norm : ∑ S, fourierWeight f S = 1)
    (degree : ∀ S, d < S.card → fourierWeight f S = 0) (influence : ∀ i, ∑ S with i ∈ S, fourierWeight f S ≤ δ) :
    HasSmallInfluences (.dirac f) d δ := by
  have only (g) (h : g ∈ (Measure.dirac f).support) : g = f := by
    by_contra ne
    simpa using (Measure.mem_support_iff_forall g).1 h {f}ᶜ (isOpen_compl_singleton.mem_nhds ne)
  exact ⟨fun g hg => only g hg ▸ norm, fun g hg => only g hg ▸ degree, fun i => by simpa using influence i⟩

/-- The sum of sixteen signs, scaled to norm one. Each of its influences is `1 / 16`. -/
def signSum (x : Fin 16 → Bool) : ℂ := (1 / 4 * ∑ i, Cube.chi {i} x : ℝ)

theorem fourierWeight_signSum (S : Finset (Fin 16)) : fourierWeight signSum S = ∑ i, if {i} = S then 1 / 16 else 0 := by
  simp only [fourierWeight_eq, signSum, Complex.ofReal_re, Complex.ofReal_im, Cube.coeff_const_mul, Cube.coeff_sum,
    Cube.coeff_chi, Cube.coeff_const, ite_self]
  by_cases h : ∃ i, {i} = S
  · obtain ⟨i, rfl⟩ := h
    norm_num
  · simp [not_exists.1 h]

/-- The hypotheses can be met by a polynomial that has zeros. -/
theorem compatibility_hypotheses_can_be_met :
    ∃ (n : ℕ) (f : (Fin n → Bool) → ℂ), HasSmallInfluences (.dirac f) 1 (1 / 15) ∧ ∃ x, f x = 0 := by
  have total (𝒮 : Finset (Finset (Fin 16))) :
      ∑ S ∈ 𝒮, fourierWeight signSum S = ∑ i, if {i} ∈ 𝒮 then 1 / 16 else 0 := by
    simp only [fourierWeight_signSum]
    rw [sum_comm]
    simp only [sum_ite_eq]
  refine ⟨16, signSum, hasSmallInfluences_dirac ?_ ?_ fun i => ?_, fun i => i.val < 8, ?_⟩
  · simp [total]
  · simp only [fourierWeight_signSum]
    exact fun S large => sum_eq_zero fun i _ => ite_eq_right (by rintro rfl; simp at large)
  · rw [total]
    norm_num
  · simp [signSum, Fin.sum_univ_succ]

/-- The indicator that a bit is `b`, scaled to norm one. -/
def bitIndicator (b : Bool) (x : Fin 1 → Bool) : ℂ := if x 0 = b then 1 + Complex.I else 0

theorem fourierWeight_bitIndicator (b : Bool) (S : Finset (Fin 1)) : fourierWeight (bitIndicator b) S = 1 / 2 := by
  rw [fourierWeight, Fintype.sum_eq_single (fun _ => b) fun x ne => by
    rw [bitIndicator, ite_eq_right fun h => ne (funext fun i => Subsingleton.elim 0 i ▸ h), zero_mul]]
  have two : ‖1 + Complex.I‖ ^ 2 = 2 := by rw [norm_sq_eq]; norm_num
  cases b <;> norm_num [bitIndicator, div_pow, two]

/-- With influences as large as `1 / 2`, the conclusion fails. -/
theorem compatibility_needs_small_influences : ∃ (n : ℕ) (f g : (Fin n → Bool) → ℂ),
    HasSmallInfluences (.dirac f) 1 (1 / 2) ∧ HasSmallInfluences (.dirac g) 1 (1 / 2) ∧ ∀ x, f x * g x = 0 := by
  have small (b : Bool) : HasSmallInfluences (.dirac (bitIndicator b)) 1 (1 / 2) := by
    refine hasSmallInfluences_dirac (by simp [fourierWeight_bitIndicator])
      (fun S large => absurd (card_le_univ S) (by simpa using large)) fun i => ?_
    have one : ∀ i : Fin 1, #{S : Finset (Fin 1) | i ∈ S} = 1 := by decide
    simp [fourierWeight_bitIndicator, one]
  exact ⟨1, _, _, small true, small false, fun x => by cases h : x 0 <;> simp [bitIndicator, h]⟩

end AaronsonAmbainis.Sanity
