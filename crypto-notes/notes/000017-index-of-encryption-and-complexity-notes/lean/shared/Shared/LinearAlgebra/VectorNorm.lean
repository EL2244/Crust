import Shared.LinearAlgebra.Definitions.Spectral
import Shared.LinearAlgebra.Positivity

/-! # The Euclidean length of a vector

Matrices act on plain functions `n → 𝕜`, where `𝕜` is `ℝ` or `ℂ`. This file has the geometry of `EuclideanSpace` in their
terms, with the inner product `star u ⬝ᵥ v`. The last section restates the main facts for real vectors. -/

noncomputable section

open Finset RCLike

namespace Matrix

variable {𝕜 𝕜' m n ι : Type*} [RCLike 𝕜] [RCLike 𝕜'] [Fintype m] [Fintype n]

/-! ## The length and its square -/

theorem l2Norm_eq_norm_toLp (v : n → 𝕜) : l2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 n)‖ := by rw [l2Norm]

theorem l2Norm_def (v : n → 𝕜) : l2Norm v = √(∑ i, ‖v i‖ ^ 2) := by rw [l2Norm, EuclideanSpace.norm_eq]

@[simp] theorem l2Norm_nonneg (v : n → 𝕜) : 0 ≤ l2Norm v := (norm_nonneg _).trans_eq (l2Norm_eq_norm_toLp v).symm

positivity_lemma l2Norm_nonneg

theorem l2Norm_sq (v : n → 𝕜) : l2Norm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by rw [l2Norm, EuclideanSpace.norm_sq_eq]

theorem l2Norm_le_iff {v : n → 𝕜} {c : ℝ} (hc : 0 ≤ c) : l2Norm v ≤ c ↔ ∑ i, ‖v i‖ ^ 2 ≤ c ^ 2 := by
  rw [← l2Norm_sq, sq_le_sq₀ (l2Norm_nonneg v) hc]

theorem l2Norm_eq_iff {v : n → 𝕜} {c : ℝ} (hc : 0 ≤ c) : l2Norm v = c ↔ ∑ i, ‖v i‖ ^ 2 = c ^ 2 := by
  rw [← l2Norm_sq, sq_eq_sq₀ (l2Norm_nonneg v) hc]

theorem star_dotProduct_self_eq_l2Norm_sq (v : n → 𝕜) : star v ⬝ᵥ v = ((l2Norm v ^ 2 : ℝ) : 𝕜) := by
  rw [l2Norm_sq, ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [ofReal_pow]; exact RCLike.conj_mul (v i)

theorem l2Norm_sq_eq_re (v : n → 𝕜) : l2Norm v ^ 2 = re (star v ⬝ᵥ v) := by
  rw [star_dotProduct_self_eq_l2Norm_sq, ofReal_re]

theorem l2Norm_eq_one_iff {v : n → 𝕜} : l2Norm v = 1 ↔ star v ⬝ᵥ v = 1 := by
  rw [star_dotProduct_self_eq_l2Norm_sq, ← ofReal_one (K := 𝕜), ofReal_inj,
    ← sq_eq_sq₀ (l2Norm_nonneg v) zero_le_one, one_pow]

theorem norm_apply_le_l2Norm (v : n → 𝕜) (i : n) : ‖v i‖ ≤ l2Norm v :=
  (PiLp.norm_apply_le (WithLp.toLp 2 v) i).trans_eq (l2Norm_eq_norm_toLp v).symm

@[simp] theorem l2Norm_zero : l2Norm (0 : n → 𝕜) = 0 := by simp [l2Norm]

@[simp] theorem l2Norm_eq_zero {v : n → 𝕜} : l2Norm v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun i => norm_le_zero_iff.1 (h ▸ norm_apply_le_l2Norm v i), fun h => h ▸ l2Norm_zero⟩

theorem l2Norm_pos {v : n → 𝕜} : 0 < l2Norm v ↔ v ≠ 0 := by
  rw [(l2Norm_nonneg v).lt_iff_ne', Ne, l2Norm_eq_zero]

/-- The length grows with the absolute values of the entries. -/
theorem l2Norm_mono {u : n → 𝕜} {v : n → 𝕜'} (h : ∀ i, ‖u i‖ ≤ ‖v i‖) : l2Norm u ≤ l2Norm v := by
  rw [l2Norm_def, l2Norm_def]
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem l2Norm_congr {u : n → 𝕜} {v : n → 𝕜'} (h : ∀ i, ‖u i‖ = ‖v i‖) : l2Norm u = l2Norm v := by
  simp only [l2Norm_def, h]

@[simp] theorem l2Norm_neg (v : n → 𝕜) : l2Norm (-v) = l2Norm v := l2Norm_congr fun _ => norm_neg _

@[simp] theorem l2Norm_star (v : n → 𝕜) : l2Norm (star v) = l2Norm v := l2Norm_congr fun _ => norm_conj _

theorem l2Norm_norm (v : n → 𝕜) : l2Norm (fun i => ‖v i‖) = l2Norm v := l2Norm_congr fun _ => norm_norm _

theorem l2Norm_ofReal (v : n → ℝ) : l2Norm (fun i => (v i : 𝕜)) = l2Norm v := l2Norm_congr fun _ => norm_ofReal _

theorem l2Norm_sub_comm (u v : n → 𝕜) : l2Norm (u - v) = l2Norm (v - u) := by rw [← neg_sub, l2Norm_neg]

theorem l2Norm_smul (c : 𝕜) (v : n → 𝕜) : l2Norm (c • v) = ‖c‖ * l2Norm v := by
  simp only [l2Norm, WithLp.toLp_smul, norm_smul]

theorem l2Norm_real_smul (c : ℝ) (v : n → 𝕜) : l2Norm (c • v) = |c| * l2Norm v := by
  rw [real_smul_eq_coe_smul (K := 𝕜), l2Norm_smul, norm_ofReal]

/-- A nonzero vector divided by its length is a unit vector. -/
theorem l2Norm_normalize {v : n → 𝕜} (hv : v ≠ 0) : l2Norm ((((l2Norm v)⁻¹ : ℝ) : 𝕜) • v) = 1 := by
  rw [l2Norm_smul, norm_ofReal, abs_of_nonneg (inv_nonneg.2 (l2Norm_nonneg v)), inv_mul_cancel₀ (l2Norm_pos.2 hv).ne']

theorem l2Norm_le_mul_of_forall {u : n → 𝕜} {v : n → 𝕜'} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖u i‖ ≤ c * ‖v i‖) :
    l2Norm u ≤ c * l2Norm v := by
  rw [← abs_of_nonneg hc, ← l2Norm_real_smul]
  exact l2Norm_mono fun i => by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]; exact h i

@[simp] theorem l2Norm_single [DecidableEq n] (i : n) (c : 𝕜) : l2Norm (Pi.single i c : n → 𝕜) = ‖c‖ := by
  rw [l2Norm_eq_iff (norm_nonneg c), sum_eq_single_of_mem i (mem_univ i) fun j _ h => by simp [h], Pi.single_eq_same]

theorem l2Norm_const (c : 𝕜) : l2Norm (fun _ : n => c) = √(Fintype.card n) * ‖c‖ := by
  rw [l2Norm_def, sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg c), card_univ]

/-! ## The inequality of Cauchy and Schwarz, and the triangle inequality -/

theorem sum_norm_mul_norm_le_l2Norm (u : n → 𝕜) (v : n → 𝕜') : ∑ i, ‖u i‖ * ‖v i‖ ≤ l2Norm u * l2Norm v := by
  rw [l2Norm_def, l2Norm_def]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem norm_dotProduct_le (u v : n → 𝕜) : ‖u ⬝ᵥ v‖ ≤ l2Norm u * l2Norm v :=
  (norm_sum_le _ _).trans <| by simpa only [norm_mul] using sum_norm_mul_norm_le_l2Norm u v

/-- The inequality of Cauchy and Schwarz. -/
theorem norm_star_dotProduct_le (u v : n → 𝕜) : ‖star u ⬝ᵥ v‖ ≤ l2Norm u * l2Norm v :=
  l2Norm_star u ▸ norm_dotProduct_le (star u) v

theorem re_star_dotProduct_le (u v : n → 𝕜) : re (star u ⬝ᵥ v) ≤ l2Norm u * l2Norm v :=
  (re_le_norm _).trans (norm_star_dotProduct_le u v)

theorem l2Norm_add_sq (u v : n → 𝕜) : l2Norm (u + v) ^ 2 = l2Norm u ^ 2 + 2 * re (star u ⬝ᵥ v) + l2Norm v ^ 2 := by
  simp only [l2Norm_sq_eq_re, star_add, add_dotProduct, dotProduct_add, _root_.map_add]
  rw [star_dotProduct v u, star_def, conj_re]
  ring

theorem l2Norm_sub_sq (u v : n → 𝕜) : l2Norm (u - v) ^ 2 = l2Norm u ^ 2 - 2 * re (star u ⬝ᵥ v) + l2Norm v ^ 2 := by
  rw [sub_eq_add_neg, l2Norm_add_sq, l2Norm_neg, dotProduct_neg, _root_.map_neg]
  ring

/-- The parallelogram law. -/
theorem l2Norm_add_sq_add_sub_sq (u v : n → 𝕜) :
    l2Norm (u + v) ^ 2 + l2Norm (u - v) ^ 2 = 2 * (l2Norm u ^ 2 + l2Norm v ^ 2) := by
  rw [l2Norm_add_sq, l2Norm_sub_sq]
  ring

theorem l2Norm_add_sq_le (u v : n → 𝕜) : l2Norm (u + v) ^ 2 ≤ 2 * (l2Norm u ^ 2 + l2Norm v ^ 2) :=
  l2Norm_add_sq_add_sub_sq u v ▸ le_add_of_nonneg_right (sq_nonneg _)

/-- The triangle inequality. -/
theorem l2Norm_add_le (u v : n → 𝕜) : l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  simp only [l2Norm, WithLp.toLp_add, norm_add_le]

theorem l2Norm_sub_le (u v : n → 𝕜) : l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  simpa only [l2Norm_neg, sub_eq_add_neg] using l2Norm_add_le u (-v)

theorem l2Norm_sub_le_add_sub (u v w : n → 𝕜) : l2Norm (u - w) ≤ l2Norm (u - v) + l2Norm (v - w) :=
  sub_add_sub_cancel u v w ▸ l2Norm_add_le _ _

theorem l2Norm_sub_l2Norm_le (u v : n → 𝕜) : l2Norm u - l2Norm v ≤ l2Norm (u - v) := by
  simpa only [sub_add_cancel, sub_le_iff_le_add] using l2Norm_add_le (u - v) v

theorem abs_l2Norm_sub_l2Norm_le (u v : n → 𝕜) : |l2Norm u - l2Norm v| ≤ l2Norm (u - v) :=
  abs_sub_le_iff.2 ⟨l2Norm_sub_l2Norm_le u v, l2Norm_sub_comm v u ▸ l2Norm_sub_l2Norm_le v u⟩

theorem l2Norm_sum_le (s : Finset ι) (v : ι → n → 𝕜) : l2Norm (∑ k ∈ s, v k) ≤ ∑ k ∈ s, l2Norm (v k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons]; exact (l2Norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem l2Norm_sum_sq_le (s : Finset ι) (v : ι → n → 𝕜) :
    l2Norm (∑ k ∈ s, v k) ^ 2 ≤ #s * ∑ k ∈ s, l2Norm (v k) ^ 2 :=
  (pow_le_pow_left₀ (l2Norm_nonneg _) (l2Norm_sum_le s v) 2).trans sq_sum_le_card_mul_sum_sq

/-- To bound the length of a vector, it suffices to bound its inner products. -/
theorem l2Norm_le_of_forall_re_le {v : n → 𝕜} {c : ℝ} (hc : 0 ≤ c) (h : ∀ u, re (star u ⬝ᵥ v) ≤ c * l2Norm u) :
    l2Norm v ≤ c := by
  obtain h0 | h0 := (l2Norm_nonneg v).eq_or_lt
  · exact h0 ▸ hc
  · exact le_of_mul_le_mul_right (by rw [← sq, l2Norm_sq_eq_re]; exact h v) h0

/-! ## Orthogonal vectors and isometries -/

/-- The theorem of Pythagoras. -/
theorem l2Norm_add_sq_of_orthogonal {u v : n → 𝕜} (h : star u ⬝ᵥ v = 0) :
    l2Norm (u + v) ^ 2 = l2Norm u ^ 2 + l2Norm v ^ 2 := by
  rw [l2Norm_add_sq, h, _root_.map_zero, mul_zero, add_zero]

theorem l2Norm_sum_sq (s : Finset ι) (v : ι → n → 𝕜) :
    l2Norm (∑ k ∈ s, v k) ^ 2 = ∑ k ∈ s, ∑ l ∈ s, re (star (v k) ⬝ᵥ v l) := by
  rw [l2Norm_sq_eq_re, star_sum, sum_dotProduct]
  simp only [dotProduct_sum, map_sum]

/-- The theorem of Pythagoras for any number of vectors. -/
theorem l2Norm_sum_sq_of_orthogonal {s : Finset ι} {v : ι → n → 𝕜}
    (h : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → star (v k) ⬝ᵥ v l = 0) : l2Norm (∑ k ∈ s, v k) ^ 2 = ∑ k ∈ s, l2Norm (v k) ^ 2 := by
  rw [l2Norm_sum_sq]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_eq_single_of_mem k hk fun l hl hlk => by rw [h k hk l hl hlk.symm, _root_.map_zero], l2Norm_sq_eq_re]

theorem l2Norm_mulVec_sq (A : Matrix m n 𝕜) (v : n → 𝕜) : l2Norm (A *ᵥ v) ^ 2 = re (star v ⬝ᵥ (Aᴴ * A) *ᵥ v) := by
  rw [l2Norm_sq_eq_re, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem l2Norm_isometry_mulVec [DecidableEq n] {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) (v : n → 𝕜) :
    l2Norm (V *ᵥ v) = l2Norm v := by
  rw [← sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _), l2Norm_mulVec_sq, hV, one_mulVec, l2Norm_sq_eq_re]

theorem l2Norm_unitary_mulVec [DecidableEq n] {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) (v : n → 𝕜) :
    l2Norm (U *ᵥ v) = l2Norm v :=
  l2Norm_isometry_mulVec (mem_unitaryGroup_iff'.1 hU) v

theorem _root_.IsStarProjection.l2Norm_mulVec_sq {P : Matrix n n 𝕜} (hP : IsStarProjection P) (v : n → 𝕜) :
    l2Norm (P *ᵥ v) ^ 2 = re (star v ⬝ᵥ P *ᵥ v) := by
  rw [Matrix.l2Norm_mulVec_sq, hP.isHermitian.eq, hP.mul_self]

/-- A projection splits a vector into two orthogonal parts. -/
theorem _root_.IsStarProjection.l2Norm_sq_add_l2Norm_sq {P : Matrix n n 𝕜} (hP : IsStarProjection P) (v : n → 𝕜) :
    l2Norm (P *ᵥ v) ^ 2 + l2Norm (v - P *ᵥ v) ^ 2 = l2Norm v ^ 2 := by
  rw [l2Norm_sub_sq, hP.l2Norm_mulVec_sq]
  ring

theorem _root_.IsStarProjection.l2Norm_mulVec_le {P : Matrix n n 𝕜} (hP : IsStarProjection P) (v : n → 𝕜) :
    l2Norm (P *ᵥ v) ≤ l2Norm v :=
  le_of_sq_le_sq (hP.l2Norm_sq_add_l2Norm_sq v ▸ le_add_of_nonneg_right (sq_nonneg _)) (l2Norm_nonneg v)

/-! ## Changing the index set -/

theorem l2Norm_comp_equiv (v : n → 𝕜) (e : m ≃ n) : l2Norm (v ∘ e) = l2Norm v := by
  rw [l2Norm_def, l2Norm_def]
  exact congrArg Real.sqrt (e.sum_comp fun i => ‖v i‖ ^ 2)

theorem l2Norm_comp_le (v : n → 𝕜) {f : m → n} (hf : f.Injective) : l2Norm (v ∘ f) ≤ l2Norm v := by
  rw [l2Norm_def, l2Norm_def]
  exact Real.sqrt_le_sqrt <| (sum_map univ ⟨f, hf⟩ fun i => ‖v i‖ ^ 2).ge.trans <|
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem l2Norm_sq_sumElim (u : m → 𝕜) (v : n → 𝕜) : l2Norm (Sum.elim u v) ^ 2 = l2Norm u ^ 2 + l2Norm v ^ 2 := by
  simp only [l2Norm_sq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem l2Norm_sq_prod (v : m × n → 𝕜) : l2Norm v ^ 2 = ∑ i, l2Norm (fun j => v (i, j)) ^ 2 := by
  simp only [l2Norm_sq, Fintype.sum_prod_type]

theorem l2Norm_sq_prod_right (v : m × n → 𝕜) : l2Norm v ^ 2 = ∑ j, l2Norm (fun i => v (i, j)) ^ 2 := by
  simp only [l2Norm_sq, Fintype.sum_prod_type_right]

/-- The length of a tensor product. -/
theorem l2Norm_tensor (u : m → 𝕜) (v : n → 𝕜) : l2Norm (fun p : m × n => u p.1 * v p.2) = l2Norm u * l2Norm v := by
  rw [l2Norm_eq_iff (mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v))]
  simp only [mul_pow, l2Norm_sq, norm_mul, Fintype.sum_prod_type, sum_mul_sum]

/-! ## Comparison with the sum and the maximum of the absolute values -/

theorem l2Norm_le_sum_norm (v : n → 𝕜) : l2Norm v ≤ ∑ i, ‖v i‖ :=
  (l2Norm_le_iff (sum_nonneg fun _ _ => norm_nonneg _)).2 (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)

theorem sum_norm_le_sqrt_card_mul_l2Norm (s : Finset n) (v : n → 𝕜) : ∑ i ∈ s, ‖v i‖ ≤ √(#s) * l2Norm v := by
  rw [l2Norm_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le <| sq_sum_le_card_mul_sum_sq.trans <| mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem l2Norm_le_sqrt_card_mul {v : n → 𝕜} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖v i‖ ≤ c) :
    l2Norm v ≤ √(Fintype.card n) * c := by
  rw [← Real.norm_of_nonneg hc] at h ⊢
  exact l2Norm_const (n := n) c ▸ l2Norm_mono h

/-! ## Real vectors -/

theorem l2Norm_sq_real (v : n → ℝ) : l2Norm v ^ 2 = ∑ i, v i ^ 2 := by
  simp only [l2Norm_sq, Real.norm_eq_abs, sq_abs]

theorem l2Norm_real (v : n → ℝ) : l2Norm v = √(∑ i, v i ^ 2) := by
  rw [← l2Norm_sq_real, Real.sqrt_sq (l2Norm_nonneg v)]

theorem dotProduct_self_eq_l2Norm_sq (v : n → ℝ) : v ⬝ᵥ v = l2Norm v ^ 2 := star_dotProduct_self_eq_l2Norm_sq v

theorem abs_apply_le_l2Norm (v : n → ℝ) (i : n) : |v i| ≤ l2Norm v := norm_apply_le_l2Norm v i

theorem abs_dotProduct_le (u v : n → ℝ) : |u ⬝ᵥ v| ≤ l2Norm u * l2Norm v := norm_dotProduct_le u v

theorem dotProduct_le_l2Norm_mul (u v : n → ℝ) : u ⬝ᵥ v ≤ l2Norm u * l2Norm v := re_star_dotProduct_le u v

theorem l2Norm_add_sq_real (u v : n → ℝ) : l2Norm (u + v) ^ 2 = l2Norm u ^ 2 + 2 * (u ⬝ᵥ v) + l2Norm v ^ 2 :=
  l2Norm_add_sq u v

theorem l2Norm_sub_sq_real (u v : n → ℝ) : l2Norm (u - v) ^ 2 = l2Norm u ^ 2 - 2 * (u ⬝ᵥ v) + l2Norm v ^ 2 :=
  l2Norm_sub_sq u v

end Matrix
