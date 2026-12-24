import Shared.Probability.Fourier.Noise

/-!
# Few bits turn a polynomial of low degree (Lemma 3.1)

Degree bounds total influence. Applied to the tensor product of a family of vector-valued polynomials, this says that on
average, where the product is long, few bits change the direction of any member of the family.
-/

noncomputable section

namespace ParityThreshold

open Finset Cube Real InnerProductGeometry RealInnerProductSpace

/-! ## Drawing in proportion to weights -/

section
variable {α : Type} [Fintype α] [Nonempty α] (W : α → ℝ) (pos : ∀ x, 0 < W x)

/-- The distribution in which the probability of `x` is proportional to `W x`. -/
def proportionalTo : Law α :=
  have total : 0 < ∑ y, W y := sum_pos (fun x _ => pos x) univ_nonempty
  .ofMass (fun x => W x / ∑ y, W y) (fun x => (div_pos (pos x) total).le) (by rw [← sum_div, div_self total.ne'])

theorem ex_proportionalTo (φ : α → ℝ) : (proportionalTo W pos).ex φ = (∑ x, W x * φ x) / ∑ x, W x := by
  rw [sum_div]
  exact sum_congr rfl fun x _ => div_mul_eq_mul_div _ _ _

end

/-! ## Angles and tensor products -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The distance from `v` to the line through `v'` is at most its distance to `v'`. -/
theorem norm_sq_mul_sin_sq_le (v v' : V) : ‖v‖ ^ 2 * sin (angle v v') ^ 2 ≤ ‖v - v'‖ ^ 2 := by
  rw [norm_sub_sq_real, ← cos_angle_mul_norm_mul_norm, sin_sq]
  linarith [sq_nonneg (‖v‖ * cos (angle v v') - ‖v'‖)]

variable {δ : Type} [Fintype δ] [DecidableEq δ] {E : δ → Type}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, FiniteDimensional ℝ (E p)]

/-- The tensor product of a family of vectors, in orthonormal coordinates. -/
def tensor (v : ∀ p, E p) : EuclideanSpace ℝ (∀ p, Fin (Module.finrank ℝ (E p))) :=
  .toLp 2 fun a => ∏ p, ⟪stdOrthonormalBasis ℝ (E p) (a p), v p⟫

theorem inner_tensor (v v' : ∀ p, E p) : ⟪tensor v, tensor v'⟫ = ∏ p, ⟪v p, v' p⟫ := by
  rw [← prod_congr rfl fun p _ => (stdOrthonormalBasis ℝ (E p)).sum_inner_mul_inner (v p) (v' p), Fintype.prod_sum]
  simp [tensor, PiLp.inner_apply, prod_mul_distrib, real_inner_comm, mul_comm]

theorem norm_tensor (v : ∀ p, E p) : ‖tensor v‖ = ∏ p, ‖v p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← prod_pow]
  simp only [← real_inner_self_eq_norm_sq, inner_tensor]

theorem cos_angle_tensor (v v' : ∀ p, E p) : cos (angle (tensor v) (tensor v')) = ∏ p, cos (angle (v p) (v' p)) := by
  simp only [cos_angle, inner_tensor, norm_tensor, prod_div_distrib, prod_mul_distrib]

/-- Whatever turns one factor turns the tensor product, since the cosines multiply. -/
theorem sin_sq_le_sin_sq_tensor (v v' : ∀ p, E p) (p : δ) :
    sin (angle (v p) (v' p)) ^ 2 ≤ sin (angle (tensor v) (tensor v')) ^ 2 := by
  rw [sin_sq, sin_sq, sub_le_sub_iff_left, cos_angle_tensor, ← prod_pow, Fintype.prod_eq_mul_prod_compl p]
  exact mul_le_of_le_one_right (sq_nonneg _) (prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => cos_sq_le_one _)

/-! ## Degree bounds turning -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- A map from the cube to a Euclidean space has degree at most `D` if its component in every direction does. -/
def VectorDegreeLE (P : (ι → Bool) → V) (D : ℕ) : Prop := ∀ v, DegreeLE (fun x => ⟪v, P x⟫) D

/-- Degree bounds total influence. -/
theorem total_influence_le {F : (ι → Bool) → ℝ} (h : DegreeLE F D) :
    ∑ x, ∑ i, (F x - F (flipAt i x)) ^ 2 ≤ 4 * D * ∑ x, F x ^ 2 := by
  have mean : ∑ i, influence F i ≤ D * (unif (ι → Bool)).ex fun x => F x ^ 2 :=
    h.sum_influence_le.trans <| mul_le_mul_of_nonneg_left
      (by rw [Law.variance_eq]; exact sub_le_self _ (sq_nonneg _)) D.cast_nonneg
  have card : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  simp only [influence, ex_unif, div_pow, ← sum_div] at mean
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right card, sum_comm] at mean
  linarith

/-- Equation (3.1): the same for a polynomial whose values are vectors. -/
theorem total_influence_vector_le {κ : Type} [Fintype κ] {Φ : (ι → Bool) → EuclideanSpace ℝ κ}
    (h : ∀ a, DegreeLE (Φ · a) D) : ∑ x, ∑ i, ‖Φ x - Φ (flipAt i x)‖ ^ 2 ≤ 4 * D * ∑ x, ‖Φ x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm, sum_comm (f := fun x a => Φ x a ^ 2), mul_sum]
  exact sum_le_sum fun a _ => total_influence_le (h a)

/-- **Lemma 3.1.** Draw `x` in proportion to the product `W` of the squared lengths of the polynomials `P p`, which are
nowhere zero. On average, the number of bits that turn any of them is at most four times their total degree. -/
theorem few_bits_turn [Nonempty δ] (P : ∀ p, (ι → Bool) → E p) (degree : δ → ℕ) (hP : ∀ p, VectorDegreeLE (P p) (degree p))
    {W : (ι → Bool) → ℝ} (pos : ∀ x, 0 < W x) (hW : ∀ x, W x = ∏ p, ‖P p x‖ ^ 2) :
    ((proportionalTo W pos).ex fun x => ∑ i, univ.sup' univ_nonempty fun p => sin (angle (P p x) (P p (flipAt i x))) ^ 2) ≤
      4 * (∑ p, degree p : ℕ) := by
  let Φ (x : ι → Bool) := tensor fun p => P p x
  have length (x) : W x = ‖Φ x‖ ^ 2 := by rw [hW, norm_tensor, prod_pow]
  have low (a) : DegreeLE (Φ · a) (∑ p, degree p) := DegreeLE.prod fun p _ => hP p _
  rw [ex_proportionalTo, div_le_iff₀ (sum_pos (fun x _ => pos x) univ_nonempty)]
  simp only [length]
  refine le_trans (sum_le_sum fun x _ => ?_) (total_influence_vector_le low)
  rw [mul_sum]
  refine sum_le_sum fun i _ => le_trans ?_ (norm_sq_mul_sin_sq_le _ _)
  exact mul_le_mul_of_nonneg_left
    (sup'_le _ _ fun p _ => sin_sq_le_sin_sq_tensor (P · x) (P · (flipAt i x)) p) (sq_nonneg _)

end ParityThreshold
