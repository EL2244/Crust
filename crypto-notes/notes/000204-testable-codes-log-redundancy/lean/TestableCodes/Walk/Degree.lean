import Shared.Algebra.Codes.Independence
import Shared.Probability.Fourier.Binary
import Shared.Probability.Fourier.LowDegree
import TestableCodes.Test.Buckets
import TestableCodes.Walk.Fourier

/-!
# The degree of a character

When `V` is the space of checks of a code, its linear functionals are the syndromes. The degree of a character is the
least number of errors with its syndrome. If the code has large distance, then a uniform check has independent values at
any few positions, and so the characters of low degree behave like the monomials of low degree on the cube.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset Module

variable {ι : Type} [Fintype ι] {V : LinearCode F₂ ι} {d : ℕ} {x x' : ι → F₂}

/-! ## Syndromes -/

variable (V) in
/-- The **syndrome** of a word gives each check its value on the word. -/
def syndrome (x : ι → F₂) : Dual F₂ V := V.dualRestrict ((dotProductBilin F₂ F₂).flip x)

@[simp] theorem syndrome_apply (f : V) : syndrome V x f = f.1 ⬝ᵥ x := rfl

theorem syndrome_eq_iff : syndrome V x = syndrome V x' ↔ Explains V x x' := DFunLike.ext_iff.trans Subtype.forall

theorem exists_fewest_errors (w : Dual F₂ V) :
    ∃ x, syndrome V x = w ∧ ∀ x', syndrome V x' = w → hammingNorm x ≤ hammingNorm x' := by
  classical
  obtain ⟨x, rfl⟩ := (Subspace.dualRestrict_surjective (W := V)).comp (dotProductEquiv F₂ ι).surjective w
  exact Set.exists_min_image {x | syndrome V x = _} hammingNorm (Set.toFinite _)
    ⟨x, LinearMap.ext fun f => dotProduct_comm f.1 x⟩

/-- A smallest pattern of errors with the syndrome `w`. -/
def errors (w : Dual F₂ V) : ι → F₂ := (exists_fewest_errors w).choose

/-- The set `S_w` of the positions of these errors. -/
def errorSet (w : Dual F₂ V) : Finset ι := Cube.ones (errors w)

/-- The **degree** of the character `χ_w`, which is the weight of `w`. -/
def degree (w : Dual F₂ V) : ℕ := hammingNorm (errors w)

theorem card_errorSet (w : Dual F₂ V) : #(errorSet w) = degree w := Cube.card_ones _

@[simp] theorem syndrome_errors (w : Dual F₂ V) : syndrome V (errors w) = w := (exists_fewest_errors w).choose_spec.1

theorem dotProduct_errors (w : Dual F₂ V) (f : V) : f.1 ⬝ᵥ errors w = w f := LinearMap.congr_fun (syndrome_errors w) f

theorem errorSet_injective : Function.Injective (errorSet (V := V)) := fun w w' same => by
  simpa using congrArg (syndrome V) (Cube.ones_bijective.1 same)

theorem errors_ne_zero {w : Dual F₂ V} (hw : w ≠ 0) : errors w ≠ 0 := fun zero =>
  hw (LinearMap.ext fun f => by rw [← dotProduct_errors, zero, dotProduct_zero, LinearMap.zero_apply])

theorem degree_le {w : Dual F₂ V} (hx : syndrome V x = w) : degree w ≤ hammingNorm x :=
  (exists_fewest_errors w).choose_spec.2 x hx

@[simp] theorem errors_zero : errors (0 : Dual F₂ V) = 0 := by
  simpa [degree] using degree_le (V := V) (x := 0) (w := 0) (LinearMap.ext fun f => dotProduct_zero f.1)

/-- The degree of a syndrome is the distance of its errors from the code. -/
theorem distanceTo_errors (w : Dual F₂ V) : distanceTo V.dual (errors w) = degree w := by
  refine le_antisymm (weight_le_iff.2 ⟨errors w, le_rfl, fun _ _ => rfl⟩) ?_
  obtain ⟨x, fewest, explains⟩ := (weight_le_iff (V := V) (w := errors w)).1 le_rfl
  have same : syndrome V x = w := (syndrome_eq_iff.2 explains).trans (syndrome_errors w)
  exact (degree_le same).trans fewest

/-- Within half the minimum distance, a syndrome determines its errors. -/
theorem errors_syndrome (distance : (2 * d : ℕ) < V.dual.minDist) (few : hammingNorm x ≤ d) :
    errors (syndrome V x) = x := by
  have fewer : hammingNorm (errors (syndrome V x)) ≤ hammingNorm x := degree_le rfl
  have codeword : x - errors (syndrome V x) ∈ V.dual := explains_iff.1 (syndrome_eq_iff.1 (syndrome_errors _))
  have light : hammingNorm (x - errors (syndrome V x)) ≤ 2 * d := (hammingNorm_sub_le _ _).trans (by omega)
  exact (sub_eq_zero.1 (lt_minDist_iff.1 distance _ codeword light)).symm

/-- In particular a single error can be located. -/
theorem errorSet_single [DecidableEq ι] (distance : (2 * d : ℕ) < V.dual.minDist) (hd : 1 ≤ d) (z : ι) :
    errorSet (syndrome V (Pi.single z 1)) = {z} := by
  have support : Cube.ones (Pi.single z 1 : ι → F₂) = {z} := by ext z'; simp [Pi.single_apply]
  rw [errorSet, errors_syndrome distance (by rwa [← Cube.card_ones, support]), support]

/-! ## Characters of low degree -/

/-- The part `A^{≤d}` of a function is the sum of its terms of degree at most `d`. -/
def lowPart (d : ℕ) (A : V → ℝ) : V → ℝ := part A (degree · ≤ d)

/-- The Fourier weight `‖A^{≤d}‖²` in the degrees up to `d`. -/
def lowWeight (d : ℕ) (A : V → ℝ) : ℝ := fourierWeight A (degree · ≤ d)

/-- The Fourier weight `‖A - A^{≤d}‖²` in the degrees above `d`. -/
def highWeight (d : ℕ) (A : V → ℝ) : ℝ := fourierWeight A (d < degree ·)

theorem lowWeight_le_one {A : V → ℝ} (bounded : ∀ f, A f ∈ Set.Icc 0 1) : lowWeight d A ≤ 1 := by
  rw [lowWeight, fourierWeight_eq]
  exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (sum_coeff_sq_le_one bounded)

/-- A character of `V` is the restriction of a character of the cube. -/
theorem chi_errorSet (w : Dual F₂ V) (f : V) : Cube.chi (errorSet w) f.1 = bitSign (w f) := by
  rw [errorSet, ← Cube.bitSign_dotProduct, dotProduct_comm, dotProduct_errors]

/-- **Equation (8.1).** The hypercontractive inequality holds on `V` as on the cube, because the fourth power of a
polynomial of degree `d` reads only `4 d` positions at a time. -/
theorem bonami (distance : (4 * d : ℕ) < V.dual.minDist) (A : V → ℝ) {p : Dual F₂ V → Prop}
    (low : ∀ w, p w → degree w ≤ d) : ((unif V).ex fun f => part A p f ^ 4) ≤ 9 ^ d * fourierWeight A p ^ 2 := by
  classical
  have independent : (law fun f : V => f.1).KWiseUniform (4 * d) :=
    V.kWiseUniform_iff.2 (LinearCode.distanceAtLeast_succ_iff.2 (lt_minDist_iff.1 distance))
  -- Extend the function to a polynomial on the whole cube. Its first four moments are the same there.
  let P (f : ι → F₂) : ℝ := ∑ w with p w, coeff A w * Cube.chi (errorSet w) f
  have polynomial : Cube.DegreeLE P d := .sum fun w hw =>
    ((Cube.degreeLE_chi _).mono ((card_errorSet w).trans_le (low w (mem_filter.1 hw).2))).const_mul _
  have moment (k : ℕ) (hk : k ≤ 4) :
      ((unif (ι → F₂)).ex fun f => P f ^ k) = (unif V).ex fun f => part A p f ^ k := by
    rw [← independent.ex_eq_of_degreeLE ((polynomial.pow k).mono (Nat.mul_le_mul_right d hk))]
    simp only [ex_law, P, chi_errorSet, part_eq]
  rw [← ex_part_sq, ← moment 4 le_rfl, ← moment 2 (by omega)]
  exact polynomial.bonami

end TestableCodes.Walk
