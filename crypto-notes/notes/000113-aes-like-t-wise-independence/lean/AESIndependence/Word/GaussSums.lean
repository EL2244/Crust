import AESIndependence.Angles.Representation
import AESIndependence.Word.Field
import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.Cube

/-!
# Gauss and Jacobi sums of operators

The paper splits a representation of a torus into characters and evaluates Gauss sums. Here the sums are left as sums of
operators, so that everything stays real. All the Gauss sums without a zero coefficient are translates of one another,
and Parseval's identity bounds their common length. The sum over the solutions of one linear equation is a sum of
`q - 1` of them.
-/

noncomputable section
namespace AESIndependence
open Finset Word
open scoped RealInnerProductSpace

variable {F ι E : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : AddChar F ℝ}

/-- The solutions of one linear equation in which no coordinate is zero. -/
def torusSolutions (m : ι → F) : Finset (ι → Fˣ) := univ.filter fun c => ∑ j, m j * (c j : F) = 0

namespace Word

omit [DecidableEq F] in
variable (F) in
/-- A binary field has a primitive character with real values, the sign of the trace. -/
theorem exists_isPrimitive [CharP F 2] : ∃ e : AddChar F ℝ, e.IsPrimitive := by
  let _ := ZMod.algebra F 2
  obtain ⟨u, hu⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨⟨fun x => bitSign (Algebra.trace (ZMod 2) F x), by simp, by simp [bitSign_add]⟩, .of_ne_one ?_⟩
  exact AddChar.ne_one_iff.2 ⟨u, by norm_num [hu]⟩

theorem sum_dot (he : e.IsPrimitive) (x : ι → F) :
    ∑ z : ι → F, e (∑ j, z j * x j) = if ∀ j, x j = 0 then (Fintype.card F : ℝ) ^ Fintype.card ι else 0 := by
  simp only [e.map_sum_eq_prod]
  rw [← Fintype.prod_sum fun j z => e (z * x j)]
  simp [AddChar.sum_mulShift _ he, prod_ite_zero]

/-- The Gauss sum of the vectors `v c`, with the coefficients `z`. -/
def vectorGaussSum (e : AddChar F ℝ) (v : (ι → Fˣ) → E) (z : ι → F) : E :=
  ∑ c : ι → Fˣ, e (∑ j, z j * (c j : F)) • v c

/-- Parseval's identity. -/
theorem sum_sq_norm_vectorGaussSum [CharP F 2] (he : e.IsPrimitive) (v : (ι → Fˣ) → E) :
    ∑ z, ‖vectorGaussSum e v z‖ ^ 2 = (Fintype.card F : ℝ) ^ Fintype.card ι * ∑ c, ‖v c‖ ^ 2 := by
  have orthogonal (c d : ι → Fˣ) : ∑ z : ι → F, e (∑ j, z j * (c j : F)) * e (∑ j, z j * (d j : F)) =
      if c = d then (Fintype.card F : ℝ) ^ Fintype.card ι else 0 := by
    simp only [← e.map_add_eq_mul, ← sum_add_distrib, ← mul_add, sum_dot he, CharTwo.add_eq_zero, funext_iff,
      Units.ext_iff]
  simp only [← real_inner_self_eq_norm_sq, vectorGaussSum, sum_inner, real_inner_smul_left]
  simp only [inner_sum, real_inner_smul_right, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, orthogonal, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem norm_vectorGaussSum_le [CharP F 2] (he : e.IsPrimitive) (ρ : OrthRep (ι → Fˣ) E) (f : E) {z : ι → F}
    (hz : ∀ j, z j ≠ 0) : ‖vectorGaussSum e (ρ · f) z‖ ≤ √(Fintype.card F : ℝ) ^ Fintype.card ι * ‖f‖ := by
  have translate (d : ι → Fˣ) : ‖vectorGaussSum e (ρ · f) fun j => z j * d j‖ = ‖vectorGaussSum e (ρ · f) z‖ := by
    rw [← ρ.norm_map d, vectorGaussSum, map_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun c => by simp [ρ.mul_apply, mul_assoc])
  let multiples : (ι → Fˣ) ↪ (ι → F) :=
    ⟨fun d j => z j * d j, fun c d h => funext fun j => Units.ext (mul_left_cancel₀ (hz j) (congrFun h j))⟩
  have part : ∑ d : ι → Fˣ, ‖vectorGaussSum e (ρ · f) fun j => z j * d j‖ ^ 2 ≤ ∑ z, ‖vectorGaussSum e (ρ · f) z‖ ^ 2 :=
    (sum_map univ multiples fun z => ‖vectorGaussSum e (ρ · f) z‖ ^ 2).ge.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
  simp only [translate, sum_sq_norm_vectorGaussSum he, ρ.norm_map, sum_const, card_univ, nsmul_eq_mul] at part
  rw [mul_left_comm] at part
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, pow_right_comm, Real.sq_sqrt cast_card_pos.le]
  exact le_of_mul_le_mul_left part (Nat.cast_pos.2 Fintype.card_pos)

/-- The indicator of an equation, expanded in characters. -/
theorem smul_sum_torusSolutions (he : e.IsPrimitive) (v : (ι → Fˣ) → E) (m : ι → F) :
    (Fintype.card F : ℝ) • ∑ c ∈ torusSolutions m, v c = ∑ c, v c + ∑ z : Fˣ, vectorGaussSum e v fun j => z * m j := by
  have expand : (Fintype.card F : ℝ) • ∑ c ∈ torusSolutions m, v c = ∑ z, vectorGaussSum e v fun j => z * m j := by
    simp only [vectorGaussSum, mul_assoc, ← mul_sum]
    rw [sum_comm, torusSolutions, sum_filter, smul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_smul, AddChar.sum_mulShift _ he]
    split_ifs <;> simp
  rw [expand, sum_eq_add_sum_units]
  simp [vectorGaussSum]

end Word

variable [CharP F 2]

theorem card_torusSolutions {m : ι → F} (hm : ∀ j, m j ≠ 0) :
    (Fintype.card F : ℝ) * (torusSolutions m).card =
      ((Fintype.card F : ℝ) - 1) ^ Fintype.card ι + ((Fintype.card F : ℝ) - 1) * (-1) ^ Fintype.card ι := by
  obtain ⟨e, he⟩ := exists_isPrimitive F
  have factor (x : F) (hx : x ≠ 0) : ∑ c : Fˣ, e (x * c) = -1 := by
    have := AddChar.sum_mulShift x he
    simp only [sum_eq_add_sum_units, ite_eq_right hx, mul_comm _ x, mul_zero, e.map_zero_eq_one, Nat.cast_zero] at this
    linarith
  have gauss (z : Fˣ) : (vectorGaussSum e (fun _ => (1 : ℝ)) fun j => z * m j) = (-1) ^ Fintype.card ι := by
    simp only [vectorGaussSum, smul_eq_mul, mul_one, e.map_sum_eq_prod]
    rw [← Fintype.prod_sum fun j (c : Fˣ) => e (z * m j * c),
      prod_congr rfl fun j _ => factor _ (mul_ne_zero z.ne_zero (hm j)), prod_const, card_univ]
  simpa [gauss, cast_card_units] using smul_sum_torusSolutions he (fun _ => (1 : ℝ)) m

/-- **Jacobi sums**, as in Lemma 12.4(a). The solutions of one linear equation average almost as well as the whole
torus. -/
theorem norm_sum_torusSolutions_le (ρ : OrthRep (ι → Fˣ) E) {m : ι → F} (hm : ∀ j, m j ≠ 0) {f : E}
    (hf : ∑ c, ρ c f = 0) :
    (Fintype.card F : ℝ) * ‖∑ c ∈ torusSolutions m, ρ c f‖ ≤
      ((Fintype.card F : ℝ) - 1) * (√(Fintype.card F : ℝ) ^ Fintype.card ι * ‖f‖) := by
  obtain ⟨e, he⟩ := exists_isPrimitive F
  calc _ = ‖(Fintype.card F : ℝ) • ∑ c ∈ torusSolutions m, ρ c f‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos cast_card_pos]
    _ ≤ ∑ z : Fˣ, ‖vectorGaussSum e (ρ · f) fun j => z * m j‖ := by
        rw [smul_sum_torusSolutions he, hf, zero_add]; exact norm_sum_le _ _
    _ ≤ ∑ _z : Fˣ, √(Fintype.card F : ℝ) ^ Fintype.card ι * ‖f‖ :=
        sum_le_sum fun z _ => norm_vectorGaussSum_le he ρ f fun j => mul_ne_zero z.ne_zero (hm j)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, cast_card_units]

end AESIndependence
