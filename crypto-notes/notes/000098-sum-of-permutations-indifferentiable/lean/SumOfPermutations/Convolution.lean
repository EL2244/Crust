import SumOfPermutations.Graph
import Shared.LinearAlgebra.OperatorNorm

/-!
# Convolutions (Lemma 8.2)

Bounds on the operator `A_φ`, which averages a function over the neighbors of a vertex with the weight `φ` on each color.
Its norm takes the place of the largest Fourier coefficient of `φ`, so the group need not be commutative.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators Matrix

/-- The Cauchy–Schwarz inequality with weights. -/
theorem sq_expect_mul_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) :
    (𝔼 i, w i * f i) ^ 2 ≤ (𝔼 i, |w i|) * 𝔼 i, |w i| * f i ^ 2 := by
  have cauchy := expect_mul_sq_le_sq_mul_sq univ (fun i => √|w i|) fun i => √|w i| * |f i|
  simp only [← mul_assoc, mul_pow, Real.mul_self_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _), sq_abs, ← abs_mul] at cauchy
  exact (sq_le_sq.2 ((abs_expect_le _ _).trans (le_abs_self _))).trans cauchy

namespace Graph
variable (Γ : Graph) (φ ψ : Γ.Z → ℝ) (f g : Γ.V → ℝ) {c : ℝ}

/-- The matrix of `A_φ`. For XOR its norm is the largest Fourier coefficient of `φ`, taken as an average and not as a sum. -/
def matrix (φ : Γ.Z → ℝ) : Matrix Γ.V Γ.V ℝ := .of fun v u => 𝔼 z, if Γ.mate v z = u then φ z else 0

theorem isHermitian_matrix (φ : Γ.Z → ℝ) : (Γ.matrix φ).IsHermitian :=
  Matrix.ext fun u v => expect_congr rfl fun z _ => if_congr (by constructor <;> rintro rfl <;> simp) rfl rfl

theorem matrix_mulVec : Γ.matrix φ *ᵥ f = Γ.A φ f := funext fun v => by
  simp only [Matrix.mulVec, dotProduct, matrix, Matrix.of_apply, expect_mul, ← expect_sum_comm]
  simp [A]

theorem matrix_add : Γ.matrix (fun z => φ z + ψ z) = Γ.matrix φ + Γ.matrix ψ := by
  ext u v
  simp only [matrix, Matrix.of_apply, Matrix.add_apply, ← expect_add_distrib, ite_add_ite, add_zero]

theorem matrix_sub : Γ.matrix (fun z => φ z - ψ z) = Γ.matrix φ - Γ.matrix ψ := by
  simp only [eq_sub_iff_add_eq, ← matrix_add, sub_add_cancel]

theorem opNorm_add_le : (Γ.matrix fun z => φ z + ψ z).opNorm ≤ (Γ.matrix φ).opNorm + (Γ.matrix ψ).opNorm :=
  Γ.matrix_add φ ψ ▸ Matrix.opNorm_add_le _ _

theorem opNorm_sub_le : (Γ.matrix fun z => φ z - ψ z).opNorm ≤ (Γ.matrix φ).opNorm + (Γ.matrix ψ).opNorm :=
  Γ.matrix_sub φ ψ ▸ Matrix.opNorm_sub_le _ _

theorem opNorm_const_mul (hc : 0 ≤ c) : (Γ.matrix fun z => c * φ z).opNorm = c * (Γ.matrix φ).opNorm := by
  have smul : (Γ.matrix fun z => c * φ z) = c • Γ.matrix φ := by
    ext u v
    simp [matrix, mul_expect]
  rw [smul, Matrix.opNorm_smul, Real.norm_of_nonneg hc]

theorem opNorm_le_iff (hc : 0 ≤ c) : (Γ.matrix φ).opNorm ≤ c ↔ ∀ f, ‖Γ.A φ f‖₂ ≤ c * ‖f‖₂ := by
  have pos := mul_pos two_pos Γ.L_pos
  have scale (f : Γ.V → ℝ) : Matrix.l2Norm f = √(2 * Γ.L) * ‖f‖₂ := by
    rw [Matrix.l2Norm_real, sum_V, Real.sqrt_mul pos.le, rms_unif]
  simp only [Matrix.opNorm_le_iff hc, matrix_mulVec, scale, mul_left_comm c, mul_le_mul_iff_right₀ (Real.sqrt_pos.2 pos)]

theorem rms_A_le {b : ℝ} (hφ : (Γ.matrix φ).opNorm ≤ c) (hf : ‖f‖₂ ≤ b) : ‖Γ.A φ f‖₂ ≤ c * b :=
  have hc := (Matrix.opNorm_nonneg _).trans hφ
  ((Γ.opNorm_le_iff φ hc).1 hφ f).trans (mul_le_mul_of_nonneg_left hf hc)

theorem conv_comm (z : Γ.Z) : Γ.conv f g z = Γ.conv g f z := by
  rw [conv, ← Γ.expect_mate z]
  simp only [conv, mate_mate, mul_comm]

/-- **Lemma 8.2(a),** for the operator. -/
theorem opNorm_le_expect_abs : (Γ.matrix φ).opNorm ≤ 𝔼 z, |φ z| := by
  have nonneg : 0 ≤ 𝔼 z, |φ z| := by positivity
  refine (Γ.opNorm_le_iff φ nonneg).2 fun f => rms_unif_le (mul_nonneg nonneg (rms_nonneg _ _)) ?_
  refine (expect_le_expect fun v _ => sq_expect_mul_le _ _).trans_eq ?_
  rw [← mul_expect, expect_comm]
  simp only [← mul_expect, Γ.expect_mate _ (f · ^ 2), ← expect_mul, mul_pow, rms_unif_sq]
  ring

/-- **Lemma 8.2(a),** for the convolution. -/
theorem abs_conv_le (z : Γ.Z) : |Γ.conv f g z| ≤ ‖f‖₂ * ‖g‖₂ :=
  (abs_expect_mul_le _ _).trans_eq (by simp only [rms_unif, Γ.expect_mate z (g · ^ 2)])

/-- **Lemma 8.2(b).** -/
theorem rms_conv_le (h : ∀ v, 𝔼 z, |g (Γ.mate v z)| ≤ c) : ‖Γ.conv f g‖₂ ≤ c * ‖f‖₂ := by
  have hc : 0 ≤ c := le_trans (by positivity) (h default)
  have mean := expect_le univ_nonempty fun v _ => h v
  rw [expect_comm] at mean
  simp only [Γ.expect_mate _ (|g ·|), Fintype.expect_const] at mean
  refine rms_unif_le (mul_nonneg hc (rms_nonneg _ _)) ?_
  calc 𝔼 z, Γ.conv f g z ^ 2
    _ ≤ 𝔼 z, c * 𝔼 v, |g (Γ.mate v z)| * f v ^ 2 := expect_le_expect fun z _ => by
      simp only [conv, mul_comm (f _)]
      exact (sq_expect_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((Γ.expect_mate z (|g ·|)).trans_le mean) (by positivity))
    _ = c * 𝔼 v, (𝔼 z, |g (Γ.mate v z)|) * f v ^ 2 := by rw [← mul_expect, expect_comm]; simp only [expect_mul]
    _ ≤ c * 𝔼 v, c * f v ^ 2 := by gcongr with v; exact h v
    _ = (c * ‖f‖₂) ^ 2 := by rw [← mul_expect, mul_pow, rms_unif_sq]; ring

/-- A random symmetry takes an edge to a uniform edge of the same color. -/
theorem ex_symmetry (v : Γ.V) (z : Γ.Z) (h : ∀ u, f (Γ.mate u z) = f u) : (Γ.symmetry.ex fun γ => f (γ v)) = 𝔼 u, f u := by
  have ends (y : Γ.V) : f y = (∑ u, (if y ∈ Γ.edge u z then 1 else 0) * f u) / 2 := by
    simp only [mem_edge_comm (u := y), ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [edge, sum_pair (Γ.mate_ne y z).symm, h]
    ring
  rw [Γ.symmetry.ex_congr fun γ => ends (γ v)]
  simp only [Law.ex_div_const, Law.ex_sum, Law.ex_mul_const, ← Law.pr_eq, mem_edge, symmetry_edge, ← mul_sum]
  rw [sum_V, ← L]
  field_simp [Γ.L_pos.ne']

/-- **Lemma 8.2(c).** -/
theorem opNorm_mul_conv_le (h : ∀ v, (Γ.symmetry.ex fun γ => g (γ v) ^ 2) ≤ c) :
    (Γ.matrix fun z => φ z * Γ.conv g g z).opNorm ≤ c * (Γ.matrix φ).opNorm := by
  have hc : 0 ≤ c := (Law.ex_nonneg _ _ fun _ => sq_nonneg _).trans (h default)
  have hφ := (Γ.matrix φ).opNorm_nonneg
  have twist (f : Γ.V → ℝ) : rms Γ.symmetry (fun γ => ‖fun v => g (γ v) * f v‖₂) ≤ √c * ‖f‖₂ := by
    refine rms_le (mul_nonneg (Real.sqrt_nonneg _) (rms_nonneg _ _)) ?_
    simp only [mul_pow, rms_sq, Real.sq_sqrt hc]
    rw [Law.ex_comm, ← Law.ex_const_mul]
    exact Law.ex_mono _ fun v => (Law.ex_mul_const _ _ _).trans_le (mul_le_mul_of_nonneg_right (h v) (sq_nonneg _))
  refine (Γ.opNorm_le_iff _ (mul_nonneg hc hφ)).2 fun f => ?_
  -- The new operator is the average of `A_φ`, multiplied on both sides by a translate of `g`.
  have average (v : Γ.V) : Γ.A (fun z => φ z * Γ.conv g g z) f v =
      Γ.symmetry.ex fun γ => g (γ v) * Γ.A φ (fun v => g (γ v) * f v) v := by
    simp only [A, mul_expect, ex_expect]
    refine expect_congr rfl fun z _ => ?_
    rw [conv, ← Γ.ex_symmetry _ v z fun u => by rw [mate_mate, mul_comm], ← Law.ex_const_mul, ← Law.ex_mul_const]
    exact Law.ex_congr_support _ fun γ hγ => by rw [Γ.symmetry_mate γ hγ]; ring
  generalize Γ.A (fun z => φ z * Γ.conv g g z) f = u at average
  obtain zero | pos := (rms_nonneg (unif _) u).eq_or_lt
  · exact zero ▸ mul_nonneg (mul_nonneg hc hφ) (rms_nonneg _ _)
  refine le_of_mul_le_mul_left ?_ pos
  calc ‖u‖₂ * ‖u‖₂
    _ = Γ.symmetry.ex fun γ => 𝔼 v, g (γ v) * u v * Γ.A φ (fun v => g (γ v) * f v) v := by
      rw [← sq, rms_unif_sq, ex_expect]
      simp only [mul_right_comm _ (u _), Law.ex_mul_const, ← average, sq]
    _ ≤ Γ.symmetry.ex fun γ => ‖fun v => g (γ v) * u v‖₂ * ((Γ.matrix φ).opNorm * ‖fun v => g (γ v) * f v‖₂) :=
      Law.ex_mono _ fun γ => (le_of_abs_le (abs_expect_mul_le _ _)).trans
        (mul_le_mul_of_nonneg_left (Γ.rms_A_le _ _ le_rfl le_rfl) (rms_nonneg _ _))
    _ ≤ (Γ.matrix φ).opNorm * (√c * ‖u‖₂ * (√c * ‖f‖₂)) := by
      simp only [mul_left_comm _ (Γ.matrix φ).opNorm, Law.ex_const_mul]
      exact mul_le_mul_of_nonneg_left ((le_of_abs_le (abs_ex_mul_le _ _ _)).trans
        (mul_le_mul (twist u) (twist f) (rms_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) pos.le))) hφ
    _ = ‖u‖₂ * (c * (Γ.matrix φ).opNorm * ‖f‖₂) := by rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]; ring

/-- **Lemma 8.2(d).** -/
theorem opNorm_point_le (z : Γ.Z) : (Γ.matrix fun z' => Γ.d * (if z = z' then 1 else 0) - 1).opNorm ≤ 1 + 1 / Γ.d := by
  have hd := Γ.d_pos
  refine (Γ.opNorm_le_iff _ (by positivity)).2 fun f => ?_
  have form : Γ.A (fun z' => Γ.d * (if z = z' then 1 else 0) - 1) f = fun v => f (Γ.mate v z) - 𝔼 z', f (Γ.mate v z') := by
    ext v
    simp only [A, sub_mul, mul_assoc, one_mul, expect_sub_distrib, ← mul_expect, ← sum_Z]
    simp
  have project (m : Γ.V → ℝ) (orthogonal : 𝔼 v, f (Γ.mate v z) * m v = 𝔼 v, m v ^ 2) :
      ‖fun v => f (Γ.mate v z) - m v‖₂ ≤ ‖f‖₂ := rms_unif_le (rms_nonneg _ _) <| by
    simp only [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib, ← mul_expect, orthogonal, Γ.expect_mate z (f · ^ 2),
      rms_unif_sq]
    linarith [show 0 ≤ 𝔼 v, m v ^ 2 by positivity]
  rw [form]
  obtain ⟨-, side, adjacent⟩ | ⟨t, adjacent⟩ := Γ.kind
  · -- The average over the neighbors is the average over the other side, which is an orthogonal projection.
    refine (project _ ?_).trans (le_mul_of_one_le_left (rms_nonneg _ _) (le_add_of_nonneg_right (by positivity)))
    have sides (v : Γ.V) : 𝔼 z', f (Γ.mate v z') = 𝔼 u with side u ≠ side v, f u := by
      rw [← expect_image (f := f) (Γ.mate_injective v).injOn]
      exact expect_congr (Finset.ext fun u => by simpa using adjacent u v) fun _ _ => rfl
    have other (v : Γ.V) (z : Γ.Z) : side (Γ.mate v z) = !side v := Bool.eq_not.2 ((adjacent _ _).1 ⟨z, rfl⟩)
    have same (z' : Γ.Z) : 𝔼 v, f (Γ.mate v z') * 𝔼 z', f (Γ.mate v z') = 𝔼 v, f (Γ.mate v z) * 𝔼 z', f (Γ.mate v z') := by
      rw [← Γ.expect_mate z', eq_comm, ← Γ.expect_mate z]
      simp only [sides, mate_mate, other]
    rw [← (expect_congr (s := univ) rfl fun z' _ => same z').trans (Fintype.expect_const _), expect_comm]
    simp only [← expect_mul, sq]
  · -- The neighbors are all the vertices but one.
    have others (v : Γ.V) : 𝔼 z', f (Γ.mate v z') = 𝔼 u, f u - 1 / Γ.d * (f v - 𝔼 u, f u) := by
      have image : univ.image (Γ.mate v) = univ.erase v := Finset.ext fun u => by simpa using adjacent u v
      have card : 2 * Γ.L = Γ.d + 1 := by rw [d_eq, t]; push_cast; ring
      rw [Fintype.expect_eq_sum_div_card, ← sum_image (f := f) (Γ.mate_injective v).injOn, image, sum_erase_eq_sub (mem_univ v),
        sum_V, card, ← d]
      field_simp
      ring
    have centered := project (fun _ => 𝔼 u, f u) (by rw [← expect_mul, Γ.expect_mate z f, Fintype.expect_const, sq])
    have shifted : ‖fun v => f v - 𝔼 u, f u‖₂ ≤ ‖f‖₂ := by
      rwa [rms_unif, ← Γ.expect_mate z fun v => (f v - 𝔼 u, f u) ^ 2, ← rms_unif]
    simp only [others, ← sub_add]
    refine (rms_add_le _ _ _).trans ?_
    rw [rms_const_mul, abs_of_pos (one_div_pos.2 hd), add_mul, one_mul]
    gcongr

end Graph
end SumOfPermutations
