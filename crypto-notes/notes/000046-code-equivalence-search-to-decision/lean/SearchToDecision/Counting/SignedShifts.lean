import SearchToDecision.Counting.Terms
import SearchToDecision.Analysis.Fourier
import SearchToDecision.Codes.FullRank

/-!
# The signs do not cancel everything

A signed term is an alternating sum of translates of one function `f (D, V)`, so in Fourier terms it is `f` times a multiplier,
which has one factor for each chosen column. If `f` depends on `D` only through its column space, its Fourier weight is spread
evenly over the column operations on the frequency, and one of these operations makes every factor large. This is the second
paragraph of part (a) in the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype F]

/-- The factor of one chosen column with the scalar `l`, at a frequency whose entries for that column are `x` and `w`. -/
def signedFactor (α l : Fˣ) (x w : F) : ℂ :=
  (χ (-(x * l + w * (l : F)⁻¹)) - χ (-(x * (α * l : Fˣ) + w * ((α * l : Fˣ) : F)⁻¹))) / 2

theorem exists_large_signedFactor {α : Fˣ} (hα : α ≠ 1) : ∃ c > 0, ∀ (x₀ x w : F) (l : Fˣ), x ≠ 0 →
    ∃ t : F, 1 + t ≠ 0 ∧ c ≤ ‖signedFactor α l (x₀ + t * x) w‖ ^ 2 := by
  have ne_one : (α : F) ≠ 1 := fun same => hα (Units.ext same)
  -- There are two elements, 1 and `β`, on which the character is not trivial.
  obtain ⟨β, β_ne, nontrivial⟩ : ∃ β : F, β ≠ 1 ∧ χ β ≠ 1 := by
    by_cases trivial : χ (α : F) = 1
    · exact ⟨1 + α, by simp, by rw [AddChar.map_add_eq_mul, trivial, mul_one]; exact χ_one_ne⟩
    · exact ⟨α, ne_one, trivial⟩
  have gap {z : F} (nontrivial : χ z ≠ 1) : 0 < ‖(χ z - 1) / 2‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 nontrivial) two_ne_zero)) 2
  refine ⟨_, lt_min (gap χ_one_ne) (gap nontrivial), fun x₀ x w l x_ne => ?_⟩
  -- The difference of the two phases is an affine function `z t` that is not constant.
  let z (t : F) : F := t * (x * l * (α - 1)) + (x₀ * l * (α - 1) + w * (((α * l : Fˣ) : F)⁻¹ - (l : F)⁻¹))
  have slope : x * l * (α - 1) ≠ 0 := mul_ne_zero (mul_ne_zero x_ne l.ne_zero) (sub_ne_zero.2 ne_one)
  have onto : z.Surjective := (add_right_surjective _).comp (mul_right_surjective₀ slope)
  have size (t : F) : ‖signedFactor α l (x₀ + t * x) w‖ = ‖(χ (z t) - 1) / 2‖ := by
    have split : -((x₀ + t * x) * l + w * (l : F)⁻¹) = z t + -((x₀ + t * x) * (α * l : Fˣ) + w * ((α * l : Fˣ) : F)⁻¹) := by
      simp only [z, Units.val_mul]
      ring
    rw [signedFactor, split, AddChar.map_add_eq_mul, ← sub_one_mul, mul_div_right_comm, norm_mul, AddChar.norm_apply, mul_one]
  -- It takes both values, 1 and `β`, and at most one of them at `t = -1`.
  obtain ⟨t, ht⟩ := onto 1
  obtain ⟨t', ht'⟩ := onto β
  obtain forbidden | allowed := eq_or_ne (1 + t) 0
  · refine ⟨t', fun again => β_ne ?_, by grw [size, ht', min_le_right]⟩
    rw [← ht', add_left_cancel (again.trans forbidden.symm), ht]
  · exact ⟨t, allowed, by grw [size, ht, min_le_left]⟩

variable [Fintype E] [DecidableEq E]

omit [Fintype F] in
/-- Adding multiples of one row to all the rows is invertible, unless it cancels that row. -/
theorem exists_unit_add_row (ι : Type) {t : E → F} {i₀ : E} (allowed : 1 + t i₀ ≠ 0) :
    ∃ U : GL E F, ∀ (W : Matrix E ι F) i c, (U.val * W) i c = W i c + t i * W i₀ c := by
  have invertible : (1 + vecMulVec t (Pi.single i₀ 1)).det ≠ 0 := by
    rwa [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, single_one_dotProduct]
  exact ⟨.mkOfDetNeZero _ invertible, fun W i c => by simp [Matrix.add_mul, vecMulVec_mul, vecMulVec_apply]⟩

variable [Fintype ρ] [Fintype ι] [DecidableEq ι] (α : Fˣ) (Y : Matrix ρ ι F) (ν : Index F E ι)
  (f : Matrix ρ E F × Matrix E ι F → ℝ)

/-- The alternating mean of the translates of `f` by the columns that `ν` chooses from `Y`. -/
def signedShift (x : Matrix ρ E F × Matrix E ι F) : ℝ :=
  𝔼 S : E → Bool, subsetSign S * f (x - (Y * (ν.rescale α S).select, (ν.rescale α S).place))

/-- The factor by which `signedShift` multiplies the Fourier weight at the frequency `b`. -/
def signedMultiplier (b : Matrix ρ E F × Matrix E ι F) : ℝ :=
  ∏ i, ‖signedFactor α (ν i).2 ((b.1ᵀ * Y) i (ν i).1) (b.2 i (ν i).1)‖ ^ 2

variable [DecidableEq ρ]

theorem mean_sq_signedShift : 𝔼 x, signedShift α Y ν f x ^ 2 = ∑ b, signedMultiplier α Y ν b * fourierWeight f b := by
  rw [← sum_fourierWeight]
  refine Finset.sum_congr rfl fun b _ => ?_
  let phase (i : E) (l : Fˣ) : F := -((b.1ᵀ * Y) i (ν i).1 * l + b.2 i (ν i).1 * (l : F)⁻¹)
  have pairing (S : E → Bool) :
      pair b (-(Y * (ν.rescale α S).select, (ν.rescale α S).place)) = ∑ i, phase i (ν.rescale α S i).2 := by
    rw [map_neg, pair_prod, pair_matrix, pair_matrix, Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => congrArg Neg.neg (congrArg₂ (· + ·) ?_ ?_)
    · simp only [Index.mul_select_apply, ← mul_assoc, ← Finset.sum_mul]
      rfl
    · simp only [Index.place, of_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']
      rfl
  have coefficient : fourier (signedShift α Y ν f) b =
      (∏ i, signedFactor α (ν i).2 ((b.1ᵀ * Y) i (ν i).1) (b.2 i (ν i).1)) * fourier f b := by
    unfold signedShift
    simp only [fourier_ex, fourier_const_mul, sub_eq_add_neg, fourier_translate, pairing, ← mul_assoc, Law.cex_mul_const]
    simp only [subsetSign, Complex.ofReal_prod, AddChar.map_sum_eq_prod, ← Finset.prod_mul_distrib]
    let term (i : E) (s : Bool) : ℂ := (if s then -1 else 1 : ℝ) * χ (phase i (if s then α * (ν i).2 else (ν i).2))
    rw [unif_pi]
    refine congrArg (· * _) ((Law.cex_pi_prod _ term).trans (Finset.prod_congr rfl fun i _ => ?_))
    change _ = (χ (phase i (ν i).2) - χ (phase i (α * (ν i).2))) / 2
    simp [term, cex_unif, neg_add_eq_sub]
  rw [fourierWeight, coefficient, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  rfl

variable {f} in
theorem fourierWeight_mul_unit (invariant : ∀ (U : GL E F) D V, f (D * U.val, V) = f (D, V)) (U : GL E F)
    (b : Matrix ρ E F × Matrix E ι F) : fourierWeight f (b.1 * U.valᵀ, b.2) = fourierWeight f b := by
  have bijective : Function.Bijective fun x : Matrix ρ E F × Matrix E ι F => (x.1 * U.val, x.2) :=
    (mul_left_injective_of_inv _ _ U.val_inv).bijective_of_finite.prodMap Function.bijective_id
  have same := fourier_comp f b bijective (b' := (b.1 * U.valᵀ, b.2)) fun x => by simp only [pair_prod, pair_mul_right]
  simp only [invariant] at same
  exact congrArg (‖·‖ ^ 2) same

/-- The variance in `D` is the Fourier weight on the frequencies whose first part is not zero. -/
theorem mean_variance_eq_sum [DecidableEq F] :
    𝔼 V, Var (fun D => f (D, V)) = ∑ b, (if b.1 = 0 then 0 else 1) * fourierWeight f b := by
  have kept := mean_autocorrelation f (fun D : Matrix ρ E F => (D, 0)) Prod.fst fun b D => by rw [pair_prod, map_zero, add_zero]
  have squares : 𝔼 D : Matrix ρ E F, 𝔼 x, f x * f (x + (D, 0)) = 𝔼 V, (𝔼 D, f (D, V)) ^ 2 := by
    rw [Law.ex_comm, ex_unif_pair, Law.ex_comm]
    refine Law.ex_congr _ fun V => ?_
    simp only [Law.ex_const_mul, Prod.mk_add_mk, add_zero, mean_add_left _ fun D => f (D, V), Law.ex_mul_const, sq]
  have total := sum_fourierWeight f
  rw [ex_unif_pair, Law.ex_comm] at total
  simp only [Law.variance_eq, Law.ex_sub]
  rw [← total, ← squares, kept, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by split <;> simp

variable (E) {α} in
open Classical in
/-- Suppose that, for every nonzero word of `Y`, a fraction `p` of the indices are valid and lie in its support. Then on average
over the valid indices, the signed shifts of `f` keep a constant share of its variance in `D`. -/
theorem signedShift_keeps_variance (hα : α ≠ 1) : ∃ c > 0,
    ∀ (ρ ι : Type) [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : Matrix ρ ι F) (f : Matrix ρ E F × Matrix E ι F → ℝ) (B : Finset ι) (p : ℝ),
    (∀ (U : GL E F) D V, f (D * U.val, V) = f (D, V)) →
    (∀ m ≠ 0, p ≤ ℙ[ν : Index F E ι, ν.Valid B ∧ ∀ i, (m ᵥ* Y) (ν i).1 ≠ 0]) →
      p * c * 𝔼 V, Var (fun D => f (D, V)) ≤
        𝔼 ν : Index F E ι, (if ν.Valid B then 1 else 0) * 𝔼 x, signedShift α Y ν f x ^ 2 := by
  obtain ⟨c, c_pos, large⟩ := exists_large_signedFactor hα
  have units : (0 : ℝ) < Nat.card (GL E F) := Nat.cast_pos.2 Nat.card_pos
  refine ⟨1 / Nat.card (GL E F) * c ^ card E, by positivity, fun ρ ι _ _ _ _ _ Y f B p invariant hits => ?_⟩
  have nonneg (ν : Index F E ι) (b) : 0 ≤ signedMultiplier α Y ν b := Finset.prod_nonneg fun _ _ => sq_nonneg _
  let K (b : Matrix ρ E F × Matrix E ι F) : ℝ := 𝔼 ν : Index F E ι, (if ν.Valid B then 1 else 0) * signedMultiplier α Y ν b
  -- The weights are unchanged by column operations `U` on the frequency, so we may average the multiplier `K` over them.
  have spread (U : GL E F) : ∑ b, K (b.1 * U.valᵀ, b.2) * fourierWeight f b = ∑ b, K b * fourierWeight f b := by
    have bijective : Function.Bijective fun b : Matrix ρ E F × Matrix E ι F => (b.1 * U.valᵀ, b.2) :=
      have := U.invertible
      (mul_left_injective_of_invertible U.valᵀ).bijective_of_finite.prodMap Function.bijective_id
    simpa only [fourierWeight_mul_unit invariant] using bijective.sum_comp fun b => K b * fourierWeight f b
  -- If the index lies in the support of a word of the frequency, then one `U` makes all the factors large.
  have lower (b : Matrix ρ E F × Matrix E ι F) (ne : b.1 ≠ 0) :
      p * (1 / Nat.card (GL E F) * c ^ card E) ≤ 𝔼 U : GL E F, K (b.1 * U.valᵀ, b.2) := by
    obtain ⟨i₀, column⟩ : ∃ i₀, b.1ᵀ i₀ ≠ 0 := Function.ne_iff.1 (transpose_eq_zero.not.2 ne)
    grw [hits _ column, Law.pr_eq, ← Law.ex_mul_const, Law.ex_comm (unif (GL E F))]
    refine Law.ex_mono _ fun (ν : Index F E ι) => ?_
    by_cases hit : ν.Valid B ∧ ∀ i, (b.1ᵀ i₀ ᵥ* Y) (ν i).1 ≠ 0
    · choose t allowed big using fun i => large ((b.1ᵀ * Y) i (ν i).1) ((b.1ᵀ * Y) i₀ (ν i).1) (b.2 i (ν i).1) (ν i).2 (hit.2 i)
      obtain ⟨U, acts⟩ := exists_unit_add_row ι (t := t) (allowed i₀)
      simp only [ite_eq_left hit, ite_eq_left hit.1, one_mul]
      refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => nonneg _ _) U)
      rw [mass_unif', ← Finset.card_univ, ← Finset.prod_const, signedMultiplier]
      gcongr with i
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, acts] using big i
    · rw [ite_eq_right hit, zero_mul]
      exact Law.ex_nonneg _ _ fun _ => mul_nonneg (by split <;> simp) (nonneg _ _)
  calc _ ≤ ∑ b, (𝔼 U : GL E F, K (b.1 * U.valᵀ, b.2)) * fourierWeight f b := by
        rw [mean_variance_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (fourierWeight_nonneg f b)
        split
        · rw [mul_zero]
          exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => mul_nonneg (by split <;> simp) (nonneg _ _)
        · next ne => exact (mul_one _).trans_le (lower b ne)
    _ = ∑ b, K b * fourierWeight f b := by
        simp only [← Law.ex_mul_const (unif (GL E F)), ← Law.ex_sum, spread, Law.ex_const]
    _ = _ := by simp only [mean_sq_signedShift, Finset.mul_sum, Law.ex_sum, ← mul_assoc, Law.ex_mul_const, K]

end SearchToDecision
